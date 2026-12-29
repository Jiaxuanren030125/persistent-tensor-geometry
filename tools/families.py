"""Build the subject catalogue from the editorial records, or check it without writes.

The default command uses only the Python standard library. The PDF compilation
and visual checks are separate. Paths are relative to the root of the edition.
"""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
WEB = 'https://github.com/Jiaxuanren030125/persistent-tensor-geometry/blob/main/'
VOLS = ('I', 'II', 'III')


def load(key):
    return json.loads((ROOT / key).read_bytes())


def ids(family):
    return [p['id'] for p in family['papers']]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def context():
    subjects = load('families/catalogue.json')
    families = [f for s in subjects for f in s['families']]
    papers = {r['id']: r for v in VOLS for r in load('volumes/PTG-'+v+'.json')['chapters']
              if r['key'] != 'Introduction'}
    questions = {r['id']: r for r in load('evidence/public-questions.json')}
    links = load('evidence/by-article.json')
    lean = load('lean/modules.json')['modules']
    proofs = {r['title']: r['entries'] for r in load('evidence/proof-lines.json')}
    keys = [f['id'] for f in families]
    check(keys == [f'{n:03d}' for n in range(1, len(families)+1)], 'Family numbering')
    check(Counter(len(f["papers"]) for f in families) == {1:29,2:16,3:11,4:7}, "Family size distribution")
    check(len({s['subject'] for s in subjects}) == len(subjects), 'Repeated subject')
    check(Counter(i for f in families for i in ids(f)) == Counter(papers.keys()), 'Article partition')
    check(set(links) == set(papers), 'By-article coverage')
    check(Counter(i for f in families for i in f.get('records', [])) == Counter(questions.keys()),
          'Each public record must have one primary home')
    check(Counter(i for f in families for i in f.get('proof_sections', [])) == Counter(proofs.keys()),
          'Each proof section must have one home')
    check(len(subjects)==10 and len(families)==63 and len(papers)==122 and len(questions)==43, 'Edition counts')
    check(sum(any(links[i]["lean"] for i in ids(f)) for f in families) == 21, 'Groups with direct Lean records')
    check(sum(bool(e["lean"]) for e in links.values())==24, 'Direct Lean entries')
    for f in families:
        k = f['id']
        check(ids(f) and f['question'].endswith('?') and f['summary'].strip(), k)
        check(set(f['related']) <= set(keys) - {k} and len(set(f['related'])) == len(f['related']), k)
        for i in f.get('records', []):
            check(set(questions[i]['papers']) & set(ids(f)), 'Question mismatch '+i)
        for p in f['papers']:
            i = p['id']
            check(p['role'] and p['abstract'], 'Missing abstract '+i)
            check(bool(p.get('lean_scope')) == bool(links[i]['lean']), 'Lean scope mismatch '+i)
            check(all(m in lean for m in links[i]['lean']), 'Unknown Lean module '+i)
    return subjects, families, papers, questions, links, lean, proofs


def tex(s):
    # Retain the small set of explicitly authored inline mathematical expressions.
    out = []
    parts = s.split('$')
    check(len(parts) % 2 == 1, 'Unbalanced math '+s)
    for j,t in enumerate(parts):
        if j % 2:
            out.append('$'+t+'$')
        else:
            out.append(t.replace('&',r'\&').replace('%',r'\%').replace('#', r'\#')
                       .replace('Č',r'\v{C}').replace('–','--').replace('’',"'"))
    return ''.join(out)


def pdf_source(subjects, families, papers, questions, links):
    direct = sum(bool(x['lean']) for x in links.values())
    groups = sum(any(links[i]['lean'] for i in ids(f)) for f in families)
    out = [r"""\documentclass[11pt,a4paper]{article}
\usepackage[a4paper,left=23mm,right=23mm,top=23mm,bottom=22mm,
  headheight=15pt,headsep=7mm,footskip=12mm]{geometry}
\usepackage{amsmath,amssymb,booktabs,fancyhdr,microtype}
\usepackage[hidelinks,unicode,bookmarksopen=true,bookmarksopenlevel=1]{hyperref}
\hypersetup{pdftitle={Persistent Tensor Geometry | Research Catalog},
  pdfsubject={Research questions, result families and manuscripts},
  pdfauthor={Persistent Tensor Geometry},pdfdisplaydoctitle=true}
\setlength{\parindent}{0pt}
\setlength{\parskip}{0pt}
\setlength{\emergencystretch}{2em}
\renewcommand{\headrulewidth}{0.35pt}
\renewcommand{\footrulewidth}{0pt}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\small\scshape\hyperlink{contents}{Persistent Tensor Geometry}}
\fancyhead[R]{\small\scshape Research Catalog}
\fancyfoot[L]{\footnotesize\hyperlink{contents}{Contents}\quad
\textperiodcentered\quad @F@ result families\quad\textperiodcentered\quad @P@ manuscripts}
\fancyfoot[R]{\footnotesize\thepage\enspace/\enspace @N@}
\fancypagestyle{opening}{\fancyhead{}\renewcommand{\headrulewidth}{0pt}}
\newcommand{\online}[2]{\href{@WEB@#1}{#2}}
\newcommand{\manuscript}[4]{\mbox{\online{#2/paper.pdf}{\textbf{#1}\enspace #3}#4}}
\newcommand{\nextpaper}{\unskip\discretionary{}{}{\hbox{\enspace\textperiodcentered\enspace}}}
\newcommand{\sep}{\unskip\enspace\textperiodcentered\enspace}
\newcommand{\entry}[3]{%
  \pdfbookmark[2]{#1. #2}{entry#1}%
  \noindent\online{families/#1.md}{\textbf{#1.\enspace #2.}}\enspace #3\par}
\newcommand{\papers}[1]{{\vspace{1.4pt}\small\raggedright #1\par}}
\newcommand{\topic}[4]{%
  \clearpage\hypertarget{subject#1}{}\pdfbookmark[1]{#2}{chapter#1}%
  {\small\scshape Subject #1\hfill #3\par}\vspace{4pt}
  {\Large\bfseries #2\par}\vspace{4pt}
  {\small #4\par}\vspace{6pt}\hrule height .35pt\relax\vspace{10pt}}
\begin{document}
\thispagestyle{opening}
\hypertarget{contents}{}\pdfbookmark[1]{Contents}{begin}
{\small\scshape Mathematics\hfill Research manuscripts\par}
\vspace{9pt}
{\LARGE\bfseries Persistent Tensor Geometry\par}
\vspace{4pt}
{\large Research Catalog\hfill\normalsize 29 December 2026\par}
\vspace{7pt}
\hrule height .55pt
\vspace{9pt}
@F@ result families in @P@ manuscripts across @S@ subjects. Each family brings
together a main argument, a single example or a group of related papers.
The first paper is the suggested entry point. Family numbers follow subject order.
Of the @F@ families, 29 contain one paper, 16 contain two, 11 contain three and
seven contain four.\par
\vspace{12pt}
{\large\bfseries Contents\par}
\vspace{3pt}
{\small\renewcommand{\arraystretch}{1.34}
\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}llrrr@{}}
\toprule
No. & Subject & Families & Papers & Page\\
\midrule"""]
    for n,s in enumerate(subjects,1):
        f = s['families']
        out.append(r'%02d & \hyperlink{subject%02d}{%s} & %s--%s & %d & \hyperlink{subject%02d}{%d}\\'
                   % (n,n,tex(s['subject']),f[0]['id'],f[-1]['id'],sum(len(ids(x)) for x in f),n,n+1))
    out.append(r"""\bottomrule
\end{tabular*}\par}
\vspace{16pt}
{\large\bfseries Three starting points\par}
\vspace{5pt}
\hyperlink{entry001.2}{\textbf{001.\enspace Convex barcodes.}}\enspace
An interleaving of cost one can coexist with arbitrarily large bottleneck cost on
compact convex intervals in the plane.\par
\vspace{5pt}
\hyperlink{entry002.2}{\textbf{002.\enspace Rank-exact resolutions.}}\enspace
Counting every term before cancellation requires a different argument from
bounding the size of a signed table.\par
\vspace{5pt}
\hyperlink{entry014.2}{\textbf{014.\enspace Cup products.}}\enspace
A joint tensor measurement distinguishes two point clouds that agree on
several familiar persistence invariants.\par
\vfill
\hrule height .35pt
\vspace{7pt}
{\small
\textbf{Reading the evidence.}\enspace
Select a family heading to open its entry in the repository.
Select an article title to open its PDF. The running header returns to this page.
The @Q@ public-question records include prior work and restricted answers.
The \textit{Lean} links open scope notes for @D@ papers in @G@ families, sometimes for a single step.
The summaries report manuscript claims. Independent review and priority remain open.\par
\vspace{7pt}
\online{FAMILIES.md}{\textbf{Manuscript map}}\sep
\online{PUBLIC-QUESTIONS.md}{Questions}\sep
\online{lean/SCOPES.md}{Lean coverage}\sep
\online{CORRECTIONS.md}{Corrections}\sep
\online{CONTENTS.md}{Volume order}\par}""")
    for n,s in enumerate(subjects,1):
        fs = s['families']
        out.append(r'\topic{%02d}{%s}{%d families\quad\textperiodcentered\quad %d manuscripts}{%s}'
                   % (n,tex(s['subject']),len(fs),sum(len(ids(f)) for f in fs),tex(s['introduction'])))
        for j,f in enumerate(fs):
            if j:
                out.append(r'\vskip 7pt plus 1fill')
            out.append(r'\entry{%s}{%s}{%s}' % (f['id'],tex(f['title']),tex(f['summary'])))
            lines = []
            for i in ids(f):
                tag = ''
                if links[i]['lean']:
                    tag = r'\,\online{families/%s.md\#lean-for-%s}{\textsuperscript{\textit{Lean}}}' % (
                        f['id'], i.lower().replace('.',''))
                lines.append(r'\manuscript{%s}{%s}{%s}{%s}' % (
                    i,papers[i]['directory'],tex(papers[i]['label']),tag))
            out.append(r'\papers{' + ('\\nextpaper'+'\n').join(lines)+'}')
        out.append(r'\vskip 2pt plus 1fill\relax')
    out.append(r'\end{document}')
    result = '\n'.join(out)
    for key,val in dict(F=len(families),P=len(papers),S=len(subjects),Q=len(questions),
                        D=direct,G=groups,N=len(subjects)+1,WEB=WEB).items():
        result = result.replace('@'+key+'@',str(val))
    return result



def family_link(f, prefix=''):
    return f"[{f['id']} · {f['title']}]({prefix}{f['id']}.md)"


def slug(label):
    return re.sub(r'[^\w -]', '', label.casefold()).replace(' ', '-')


def article_routes(subjects, families, papers, questions, links, lean, proofs):
    by_family = {f['id']: f for f in families}
    home = {i:f for f in families for i in ids(f)}
    q_home = {i:f for f in families for i in f.get('records', [])}
    short = {i:p for f in families for i,p in zip(ids(f),f['papers'])}
    by_paper = defaultdict(list)
    for k,q in questions.items():
        for i in q['papers']:
            by_paper[i].append(k)
    def full_title(i):
        p = ROOT / papers[i]['directory'] / 'README.md'
        first=p.read_text(encoding='utf-8').splitlines()[0]
        t=re.fullmatch(r'# \[(.+)\]\(paper\.pdf\)',first)
        check(t is not None, 'Manuscript title '+i)
        return t[1]
    titles={i:full_title(i) for i in papers}
    # Keep clickable reference destinations next to a short, deliberately scoped claim.
    ledgers = {v:(ROOT/f'records/contributions-{v}.md').read_text(encoding='utf8') for v in VOLS}
    anchor = {}
    for i,r in papers.items():
        label = next(x[3:] for x in ledgers[r['volume']].splitlines() if x.startswith('## '+i+' '))
        anchor[i] = 'records/contributions-'+r['volume']+'.md#'+slug(label)
    nav = ('[Research catalog](overview/Catalog.pdf) · [Index by article](families/README.md) · '
           '[Public questions](PUBLIC-QUESTIONS.md) · [Proof map](overview/ProofMap.pdf) · '
           '[Formal scope](lean/SCOPES.md) · [Sources](sources/README.md)')
    index = ['# Persistent Tensor Geometry', '## Manuscript map by result family',nav,
             'The collection has **%d subjects, %d result families and %d manuscripts**. '
             'Choose a family for the question, an account of each paper, prior work, formal evidence and related results. '
             'The first manuscript is the suggested starting point. Titles open PDFs. Each description links the paper to related work and gives a citation and build instructions. The three volume introductions are indexed separately in the [volume contents](CONTENTS.md).'
             % (len(subjects), len(families), len(papers)),
             'The descriptions summarize research drafts. A family can contain several papers on a single problem or several distinct consequences of one argument. '
             'The [question ledger](PUBLIC-QUESTIONS.md) includes partial cases, examples and prior answers. Neither a family count nor a question count measures independently confirmed solutions.',
             '## Subjects']
    tbl=['| Subject | Family IDs | Groups | Papers | Question records | Papers with Lean links |',
         '|---|:---:|---:|---:|---:|---:|']
    for n,s in enumerate(subjects,1):
        fs = s['families']
        title = f"{n:02d}. {s['subject']}"
        a = [i for f in fs for i in ids(f)]
        tbl.append(f"| [{title}](#{slug(title)}) | {fs[0]['id']}–{fs[-1]['id']} | {len(fs)} | {len(a)} | "
                   f"{sum(len(f.get('records', [])) for f in fs)} | {sum(bool(links[i]['lean']) for i in a)} |")
    tbl.append(f"| **Total** | | **{len(families)}** | **{len(papers)}** | **{len(questions)}** | **{sum(bool(x['lean']) for x in links.values())}** |")
    index.extend(['\n'.join(tbl),
                  'Each paper and public-question record has one primary home. Related entries link across families. '
                  'A direct Lean link may cover one step. Finite checks are listed separately. '
                  'For comparison, see the [organization of the reference collection](sources/Organization.md).'])
    result = {}
    reverse = ['# From article identifiers to result families',
               '[Manuscript map](../FAMILIES.md) · [Catalog PDF](../overview/Catalog.pdf) · '
               '[Question index](Questions.md) · [Full evidence](../records/ByArticle.md) · [Editorial data](catalogue.json)',
               'The first link opens the manuscript description and files. The family link opens the question and all companion manuscripts. '
               'An entry in the Lean column points to the precise scope and replay files. A blank entry means no direct assignment in the evidence index.']
    for v in VOLS:
        rows = ['| Article | Family | Role | Lean |','|---|---|---|---|']
        for i,p in papers.items():
            if p['volume'] != v:
                continue
            f = home[i]
            tag = ('[Scope]('+f['id']+'.md#lean-for-'+slug(i)+')') if links[i]['lean'] else ''
            rows.append(f"| [{i} · {p['label']}](../{p['directory']}/README.md) | {family_link(f)} | {short[i]['role']} | {tag} |")
        reverse += ['## Volume '+v, '\n'.join(rows)]
    result['families/README.md'] = '\n\n'.join(reverse)
    question_index=['# From a published question to a result family',
                    '[Manuscript map](../FAMILIES.md) · [Full statements and qualifications](../PUBLIC-QUESTIONS.md) · [Priority corrections](../CORRECTIONS.md)',
                    'Each row retains the original ledger category and links to the cited source. '
                    'The family is the primary reading route. Other relevant papers are linked from that family. '
                    'These are candidate responses and reference points for review.']
    for kind in ('Conjecture','Question','Scoped','Example','Corollary','Prior'):
        rows = ['| ID | Published prompt | Primary family |','|---|---|---|']
        for qid,q in questions.items():
            if q['kind'] == kind:
                rows.append(f"| {qid} | [{q['source']}]({q['url']}) | {family_link(q_home[qid])} |")
        question_index += ['## '+kind+' · '+str(len(rows)-2), '\n'.join(rows)]
    result['families/Questions.md'] = '\n\n'.join(question_index)
    for n,s in enumerate(subjects,1):
        title = f"{n:02d}. {s['subject']}"
        index.extend(['## '+title, s['introduction']+' [Catalog page '+str(n+1)+'](overview/Catalog.pdf#page='+str(n+1)+')'])
        for f in s['families']:
            k = f['id']
            index.extend([f'<a name="family-{k}"></a>', '### '+family_link(f,'families/'), f['summary']])
            for i in ids(f):
                loc=papers[i]['directory']
                index.extend([f"[{titles[i]}]({loc}/paper.pdf) · [{i} · Description and files]({loc}/README.md)",
                              short[i]['abstract']])
            out = [f"# {k}. {f['title']}",
                   f"[{title}](../FAMILIES.md#{slug(title)}) · [Catalog p. {n+1}](../overview/Catalog.pdf#page={n+1}) · "
                   '[By article](README.md) · [By question](Questions.md)',
                   '**'+f['question']+'**',f['summary'],
                   '## Manuscripts in reading order']
            for art in f['papers']:
                i=art['id']
                p=papers[i]
                locator=p['directory']
                role=art['role']
                a,b=p['pages']
                extra = (f"[Description and citation](../{locator}/README.md) · [LaTeX](../{locator}/paper.tex) · [Volume {p['volume']}, pp. {a}–{b}]"
                         f"(../volumes/PTG-{p['volume']}.pdf#page={a}) · [Statement records](../{anchor[i]})")
                if links[i]['lean']:
                    extra+=f' · [Lean scope](#lean-for-{slug(i)})'
                if links[i]['checks']:
                    extra+=f' · [Finite checks](#checks-for-{slug(i)})'
                out += [f"### [{i} · {p['label']}](../{locator}/paper.pdf)",
                        f"**{role}.** {art['abstract']}",extra]
            if f.get('records'):
                out += ['## Published questions and earlier work']
                for qid in f['records']:
                    q=questions[qid]
                    also = [i for i in q['papers'] if i not in ids(f)]
                    out += [f"**{qid} · {q['kind']}** · [{q['source']}]({q['url']})",q['result'],q['qualification']]
                    if also:
                        out.append('The same question is discussed in '+' · '.join(f"[{i}, family {home[i]['id']}]({home[i]['id']}.md)" for i in also))
            shared=sorted({qid for i in ids(f) for qid in by_paper[i] if q_home[qid]['id']!=k})
            if shared:
                out.append('A related record appears in '+' · '.join(
                    f"[{qid} · {questions[qid]['source']}]({q_home[qid]['id']}.md)" for qid in shared))
            lead=[i for i in ids(f) if links[i]['lean']]
            examples=[i for i in ids(f) if links[i]['checks']]
            if lead or f.get('proof_sections'):
                out += ['## Formal evidence',
                        'Lean checks declarations with their stated hypotheses. The links below identify the scope of the formalization. '
                        'The [formal guide](../lean/SCOPES.md) describes dependencies and remaining paper arguments.']
                for i in lead:
                    out += ['### Lean for '+i,short[i]['lean_scope']]
                    records=[]
                    for m in links[i]['lean']:
                        link=lean[m]
                        records.append(f"- [{link['module']}](../{link['file']}) · [Replay log](../{link['log']})")
                    out.append('\n'.join(records))
                if f.get('proof_sections'):
                    out += ['### Selected declarations']
                    for group in f['proof_sections']:
                        targets = ['['+e['name']+'](../'+e['lean']+'#L'+str(e['number'])+')' for e in proofs[group]]
                        out.append('**['+group+'](../overview/README.md#'+slug(group)+')**\n\n'+' · '.join(targets))
            else:
                out += ['## Evidence',
                        'No direct Lean entry is assigned to these papers in the [article index](../records/ByArticle.md). '
                        'Some arguments use results from other papers.']
            if examples:
                out += ['## Finite computations',
                        'The scripts check specified examples or finite ranges. See the [replay instructions](../REPRODUCE.md) for their inputs and limitations.']
                for i in examples:
                    out += ['### Checks for '+i, ' · '.join('['+Path(path).name+'](../'+path+')' for path in links[i]['checks'])]
            out += ['## Related families','\n'.join('- '+family_link(by_family[other]) for other in f['related'])]
            pos = int(k)
            end=[]
            if pos>1:
                end.append(f'[Previous family]({pos-1:03d}.md)')
            end.append('[All subjects](../FAMILIES.md#subjects)')
            if pos<len(families):
                end.append(f'[Next family]({pos+1:03d}.md)')
            out += ['---',' · '.join(end),
                    '[Corrections](../CORRECTIONS.md) · [Review guide](../REVIEW.md)']
            result['families/'+k+'.md']='\n\n'.join(out)
        index.append('[Back to subjects](#subjects)')
    index.extend(['## Navigation and evidence',
                  '[Published questions by family](families/Questions.md) · [Reverse index](families/README.md) · '
                  '[Editorial data](families/catalogue.json) · [How to rebuild](REPRODUCE.md#result-families) · [Priority notes](CORRECTIONS.md)'])
    result['FAMILIES.md']='\n\n'.join(index)
    # GitHub displays these pages when a reader opens a volume directory.
    headings={
        'I': 'Joint observations in multiparameter persistence',
        'II': 'Realization, coefficients and computation',
        'III': 'Reconstruction and comparison'}
    sections={
        'I.01':'Foundational comparisons and recovery', 'I.S01':'Supplementary studies',
        'II.01':'Homotopy and realization', 'II.07':'Measurements and complexity',
        'II.19':'Arithmetic and operations', 'II.25':'Reconstruction and metrics',
        'III.01':'Counts, interleavings and distances', 'III.13':'Reconstruction by tensor operations',
        'III.25':'Computation and obstruction', 'III.37':'Stabilization, geometry and statistics',
        'III.50':'Filtrations and related problems'}
    for v in VOLS:
        notes=[f'# Volume {v}. '+headings[v],
               f'[All manuscripts](../README.md) · [Introduction](00-Introduction/README.md) · '
               f'[Complete volume](../../volumes/PTG-{v}.pdf) · [Result families](../../FAMILIES.md)']
        for i,p in papers.items():
            if p['volume']!=v:
                continue
            if i in sections:
                notes.append('## '+sections[i])
            directory=Path(p['directory']).name
            notes.extend([f"**[{i} · {titles[i]}]({directory}/README.md)** · [PDF]({directory}/paper.pdf)",
                          short[i]['abstract']])
        result['preprints/'+v+'/README.md']='\n\n'.join(notes)
    return result


def source_map():
    """Use the local bibliography. The subject order comes from the reference PDF."""
    ref = load('sources/organization.json')
    base = 'https://github.com/openai/math/blob/' + ref['commit'] + '/'
    subjects = ref['disciplines']
    bib = defaultdict(list)
    for r in load('sources/catalogue.json'):
        check(r['url'].startswith(base+'preprints/'), 'Mixed source snapshots')
        bib[r['family']].append(r)
    listings = [x for s in subjects for x in s['groups']]
    check(Counter(i for i,_,_ in listings)==Counter(bib.keys()),'Reference subjects')
    check(len({row['url'] for a in bib.values() for row in a})==764,'Reference paper links')
    check(len(subjects)==17 and len(bib)==382 and all(
        min(t[1] for t in s['groups'])==s['first_page'] for s in subjects), 'Reference counts')
    dist = Counter(map(len, bib.values()))
    check(dist[1]==206 and dist[2]==98 and max(dist)==14, 'Reference distribution')
    chapter=['# How the reference collection is organized',
             f"[OpenAI mathematics]({base}README.md) · [Overview]({base}overview.pdf) · "
             f"[Manuscript map]({base}CONTENTS.md) · [Formalization catalogue]({base}lean/formalization.yaml) · "
             '[PTG manuscript map](../FAMILIES.md)',
             'The 25 December 2026 overview places **382 result families and 764 manuscripts in 17 subjects**. '
             'A family can contain a main result, a consequence, a supporting argument or an alternative proof. '
             'The overview groups results by subject. The manuscript map gives a description followed by paper titles and abstracts. '
             'Verification is recorded separately. The numbers are identifiers, with gaps in the sequence up to 387.',
             '## Size of a family',
             '| Papers per family | '+' | '.join(str(n) for n in sorted(dist))+' |\n|---|'+'---:|'*len(dist)
             +'\n| Families | '+' | '.join(str(dist[n]) for n in sorted(dist))+' |',
             'The mean is two. The most frequent size is one. The largest family, 034, has fourteen papers. '
             'PTG likewise gives a single paper its own family when it addresses a distinct question.',
             '## Subjects']
    stats=['| Subject | Overview page | Families | Papers |','|---|---:|---:|---:|']
    for s in subjects:
        n=s['first_page']
        stats.append(f"| [{s['name']}](#{slug(s['name'])}) | [{n}]({base}overview.pdf#page={n}) | "
                     f"{len(s['groups'])} | {sum(len(bib[i]) for i,_,_ in s['groups'])} |")
    stats.append('| **Total** | | **382** | **764** |')
    chapter += ['\n'.join(stats), '## Four examples relevant to PTG',
                f"- [379]({base}CONTENTS.md#family-379) opens with a tensor construction. Six further papers use related tools in complexity and combinatorics. PTG [013](../families/013.md) asks what can be recovered from such measurements, and [014](../families/014.md) compares them with separate cup-product observations.",
                f"- [382]({base}CONTENTS.md#family-382) brings eight papers on arithmetic tensor geometry, periods and applications together. The [core guide](Core.md) isolates the cut formula and the restrictions on local comparison data used in the persistence setting.",
                f"- [387]({base}CONTENTS.md#family-387) combines four synthetic arithmetic cohomology papers with four other manuscripts on arithmetic applications. See [019](../families/019.md) for finite probe arguments and [024](../families/024.md) for a different, arithmetic filtration. A thematic connection does not imply dependence on an entire source theory.",
                f"- [102]({base}CONTENTS.md?plain=1#L{next(t[2] for t in listings if t[0]==102)}) contains five complexity papers. The fourth supplies an explicit external input to the metric transport study in [054](../families/054.md).",
                '## Source index',
                'This bibliography preserves the order of the overview. Each family number links to the source lines for that family. '
                'The first title and numbered companions link to the individual PDFs. The ordering is bibliographic and makes no judgement on any claim. '
                'See [source coverage](README.md) for the distinction between screening, reading and theorem-level use.',
                'The [subject register](organization.json) stores triples of family number, overview page and starting line of the source map. '
                'The 764 manuscript destinations were compared with the PDF links within each subject. '
                'The [bibliography](catalogue.json) records the pinned revision. PTG is an independent research collection.']
    def link(r):
        return r['url'].replace('(','%28').replace(')','%29')
    for s in subjects:
        rows=['| Family | First manuscript | Other manuscripts in order |','|---|---|---|']
        for i,pg,line in s['groups']:
            papers=bib[i]
            check(all(x['key']==f'F{i:03d}-{j:02d}' for j,x in enumerate(papers,1)), 'Source ordering')
            more=' · '.join(f'[{j}]({link(x)})' for j,x in enumerate(papers[1:],2))
            title=papers[0]['title'].replace('<','&lt;').replace('>','&gt;')
            rows.append(f"| [{i:03d}]({base}CONTENTS.md?plain=1#L{line}) | [{title}]({link(papers[0])}) | {more} |")
        chapter+=['## '+s['name'], '\n'.join(rows),'[Back to subjects](#subjects)']
    return '\n\n'.join(chapter)


def generate():
    c = context()
    docs = article_routes(*c)
    docs['overview/Catalog.tex'] = pdf_source(*c[:5])
    docs['sources/Organization.md'] = source_map()
    return {name: (s.rstrip()+'\n').encode('utf-8') for name,s in docs.items()}


def validate_fragments(docs):
    """Check the local section targets in the generated Markdown pages."""
    headings={}
    for key,data in docs.items():
        if not key.endswith('.md'):
            continue
        for url in re.findall(r'\]\(([^()\s]*#[^()\s]+)\)',data.decode('utf8')):
            if url.startswith('https://'):
                continue
            path,frag = url.split('#',1)
            file = ((ROOT / key).parent / path).resolve() if path else ROOT / key
            check(file.is_relative_to(ROOT) and file.is_file(), f'{key} > {url}')
            if file.suffix=='.md':
                if file not in headings:
                    headings[file] = {slug(s) for s in re.findall(
                        r'(?m)^#+ (.+)$',file.read_text(encoding='utf8'))}
                check(frag in headings[file], f'Unknown heading {key} > {url}')
            elif file.suffix=='.lean':
                check(frag[0]=='L' and 0<int(frag[1:])<=len(file.read_text(encoding='utf8').splitlines()),
                      f'Unknown line {key} > {url}')
            elif file.suffix=='.pdf':
                check(re.fullmatch(r'page=[1-9][0-9]*',frag),f'Page fragment {key} > {url}')


def validate_manuscripts():
    """Check manuscript notes against the originals and the formal scope register."""
    front = (ROOT/'CONTENTS.md').read_text(encoding='utf8')
    data = {a['id']:(f['id'],a) for s in load('families/catalogue.json')
            for f in s['families'] for a in f['papers']}
    evidence = load('evidence/by-article.json')
    expected = set()
    declarations = 0
    keys = set()
    citations = []
    lean_count = 0
    notes = {}
    for v in VOLS:
        for r in load('volumes/PTG-'+v+'.json')['chapters']:
            i,folder = r['id'],r['directory']
            expected.add(folder+'/README.md')
            check(folder+'/README.md' in front, 'Missing index entry '+i)
            text = (ROOT/folder/'README.md').read_text(encoding='utf8')
            notes[folder+'/README.md'] = text.encode('utf8')
            source = (ROOT/folder/'paper.tex').read_text(encoding='utf-8-sig')
            title = re.search(r'pdftitle\s*=\s*\{([^{}]+)\}',source)
            check(title is not None,'Missing PDF title '+i)
            label = ' '.join(title[1].split())
            check(text.startswith('# ['+label.replace('--','–')+'](paper.pdf)\n'), 'Incorrect title '+i)
            check('python -B ../../../tools/recompile.py '+i+'\n' in text, 'Incorrect build '+i)
            check(f'../../../volumes/PTG-{v}.pdf#page={r["pages"][0]})' in text, 'Incorrect page '+i)
            for include in (ROOT/folder).glob('*.inc'):
                check(']('+include.name+')' in text, 'Missing include '+include.name)
            key = 'PTG-'+i.replace('.','-')+'-2026'
            check(key not in keys and text.count('@misc{'+key+',')==1, 'Citation key '+i)
            keys.add(key)
            citations.append(re.search(r'@misc\{.*?\n\}',text,re.S)[0])
            check(text.count('\n## Citation\n')==1, 'Citation section '+i)
            check('title = {{'+label+'}}' in text, 'Citation title '+i)
            check(re.search(r'url = \{https://github\.com/Jiaxuanren030125/persistent-tensor-geometry/blob/'
                            r'[a-f0-9]{40}/'+re.escape(folder)+r'/paper\.pdf\}',text), 'Unversioned citation '+i)
            check('](ptg:' not in text and '](root:' not in text,'Unresolved reference '+i)
            if r['key']=='Introduction':
                continue
            k,a = data[i]
            check('](../../../families/'+k+'.md)' in text, 'Family mismatch '+i)
            formal = bool(evidence[i]['lean'])
            check(formal==('## Lean formalization\n' in text), 'Formal coverage mismatch '+i)
            check(bool(evidence[i]['checks'])==('#checks-for-'+slug(i)+')' in text), 'Example coverage mismatch '+i)
            matches = re.findall(r'\[(\w+)\]\(\.\./\.\./\.\./(lean/src/[^()]+\.lean)#L(\d+)\)',text)
            check(bool(matches)==formal,'Missing or unexpected Lean source '+i)
            if formal:
                lean_count+=1
                check(a['lean_scope'] in text and k+'.md#lean-for-'+slug(i)+')' in text,'Scope mismatch '+i)
            for token,file,n in matches:
                lines=(ROOT/file).read_text(encoding='utf-8-sig').splitlines()
                check(1<=int(n)<=len(lines) and re.search(
                    r'\b(?:theorem|lemma|def|abbrev)\s+(?:\w+\.)*'+re.escape(token)+r'\b',lines[int(n)-1]),
                    'Wrong source declaration '+i+' '+file+' '+token)
                declarations+=1
    check(expected=={f.relative_to(ROOT).as_posix() for f in (ROOT/'preprints').glob('*/*/README.md')},
          'Manuscript inventory')
    check(('\n\n'.join(citations)+'\n').encode('utf8')==(ROOT/'CITATIONS.bib').read_bytes(), 'Citation file drift')
    validate_fragments(notes)
    print('Manuscript descriptions and citations',len(keys),'with direct Lean coverage',lean_count,
          'declaration links',declarations)


def run(write=False):
    docs=generate()
    for name,data in docs.items():
        p=ROOT/name
        if write:
            p.write_bytes(data)
        else:
            check(p.read_bytes()==data, 'Outdated family record '+name)
    validate_fragments(docs)
    validate_manuscripts()
    print('Family catalog verified against article, question, source and proof registers',len(docs),'files')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true',help='Rebuild generated Markdown and LaTeX only')
    run(ap.parse_args().write)
