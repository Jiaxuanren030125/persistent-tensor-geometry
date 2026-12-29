"""Map the public-facing statement links to their source, replay group and declared scope."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re

root = Path(__file__).resolve().parents[1]


def read(file):
    return json.loads((root / file).read_bytes())


def generate():
    library = read('lean/modules.json')
    modules = library['modules']
    by_file = {m['file']: k for k, m in modules.items()}
    families = read('families/catalogue.json')
    entries = {p['id']: (f['id'], p) for s in families for f in s['families'] for p in f['papers']}
    links = read('evidence/by-article.json')
    articles = {a['id']: a for v in ['I', 'II', 'III']
                for a in read('volumes/PTG-' + v + '.json')['chapters'] if a['key'] != 'Introduction'}
    selected = []
    for article, row in articles.items():
        if not links[article]['lean']:
            continue
        paper = row['directory'] + '/README.md'
        text = (root / paper).read_text(encoding='utf8')
        section = text.split('## Lean formalization\n', 1)[1].split('\n## Manuscript files', 1)[0]
        family, work = entries[article]
        assert work['lean_scope'] in section
        declarations = []
        for token, file, line in re.findall(
                r'\[(\w+)\]\(\.\./\.\./\.\./(lean/src/[^()]+\.lean)#L(\d+)\)', section):
            key = by_file[file]
            info = modules[key]
            data = (root / file).read_bytes()
            assert sha256(data).hexdigest() == info['sha256']
            first = data.decode('utf-8-sig').splitlines()[int(line)-1].strip()
            assert re.search(r'\btheorem\s+(?:\w+\.)*' + token + r'\b', first), (file, token, line)
            options = [g for g, seq in library['groups'].items() if key in seq]
            group = min(options, key=lambda g: len(library['groups'][g]))
            declarations.append(dict(name=token, file=file, line=int(line), first_line=first,
                                     group=group, module=key, log=info['log'], sha256=info['sha256']))
        assert declarations, article
        selected.append(dict(article=article, title=row['label'], note=paper, family=family,
                             scope=work['lean_scope'], declarations=declarations))
    assert len(selected) == 24 and sum(len(p['declarations']) for p in selected) == 28
    assert len({p['family'] for p in selected}) == 21
    markdown = [
        '# Lean statements by manuscript',
        '[How to review a claim](../REVIEW.md) · [All formal groups](README.md) · '
        '[Coverage notes](SCOPES.md) · [Machine-readable index](statements.json)',
        'These 28 links locate selected declarations for 24 papers in 21 families. The name shown is the '
        'local declaration name at the indicated line. The source gives the namespace and all hypotheses. '
        'A module log records compilation and replay. An axiom report can be in a downstream audit file.',
        'The paper links explain the claim and its relation to the cited problem. A formal statement may establish '
        'one direction, a single example or an algebraic step. No proportion of fully verified papers is inferred.',
        'After [setting up Lean](../REPRODUCE.md#lean-and-kernel-replay), run the command under an entry from '
        'the repository root. Some inputs occur in several groups. The index gives a shortest containing group '
        'for each selected file.']
    for i in selected:
        n = i['article']
        markdown.extend([f"## {n} · {i['title']}", f"[Manuscript](../{i['note']}) · "
                         f"[Family {i['family']}](../families/{i['family']}.md)", i['scope']])
        lines = []
        for decl in i['declarations']:
            path = decl['file'].removeprefix('lean/')
            lines.append(f"- [{decl['name']}]({path}#L{decl['line']}) · "
                         f"[Module log](../{decl['log']})")
        order = list(dict.fromkeys(d['group'] for d in i['declarations']))
        markdown.extend(['\n'.join(lines), '~~~sh\npython -B lean/replay.py '+' '.join(order)+'\n~~~'])
    obj = dict(toolchain=library['toolchain'], mathlib=library['mathlib'], entries=selected)
    return {'lean/STATEMENTS.md': '\n\n'.join(markdown)+'\n',
            'lean/statements.json': json.dumps(obj, ensure_ascii=False, indent=2)+'\n'}


def run(write=False):
    for filename, data in generate().items():
        dest = root / filename
        if write:
            dest.write_text(data, encoding='utf8', newline='\n')
        else:
            assert dest.read_bytes() == data.encode('utf8'), filename
    print('Selected statement links verified for 24 papers and 21 families')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions are required')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write', action='store_true')
    run(cli.parse_args().write)
