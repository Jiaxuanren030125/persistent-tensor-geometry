"""Locate a result in the PTG manuscript collection without opening a merged volume."""
from pathlib import Path
import argparse,json,textwrap,sys,re
root=Path(__file__).resolve().parents[1]
def load(p):return json.loads((root/p).read_text(encoding='utf8'))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('query',nargs='*',help='Words that must all occur in one record')
    parser.add_argument('--set',choices=['contributions','questions','lean','reading','families'],default='contributions')
    parser.add_argument('--article',help='Article ID, such as III.01')
    parser.add_argument('--family',help='Result family, such as 002. For questions this uses the primary family.')
    parser.add_argument('--kind',help='Classification in the contribution or question ledger')
    parser.add_argument('--included',action='store_true',help='Return only selected independent and transfer entries')
    parser.add_argument('--limit',type=int,default=12)
    parser.add_argument('--json',action='store_true')
    a=parser.parse_args()
    articles={r['id']:r for v in ('I','II','III') for r in load('volumes/PTG-'+v+'.json')['chapters']}
    families={f['id']:(s['subject'],f) for s in load('families/catalogue.json') for f in s['families']}
    if a.family is not None:
        a.family=a.family.zfill(3)
        if a.family not in families:parser.error('Unknown family ID')
        selected=families[a.family][1]
        members={p['id'] for p in selected['papers']}
    if a.article and a.article not in articles:parser.error('Unknown article ID')
    if a.included and a.set!='contributions':parser.error('--included requires the contributions set')
    if a.limit<0:parser.error('--limit must be nonnegative')
    def rows():
        if a.set=='families':
            for k,(s,f) in families.items():
                yield dict(id=k,article=' '.join(p['id'] for p in f['papers']),kind='Family',
                    source=f['title'],subject=s,text=f['question']+' '+f['summary'],
                    note=' · '.join(p['id']+' ('+p['role']+') '+articles[p['id']]['label'] for p in f['papers']),
                    where='families/'+k+'.md',evidence=' '.join(f.get('records',[])),
                    abstracts=[p['abstract'] for p in f['papers']])
        elif a.set=='contributions':
            for e in load('evidence/contributions.json'):
                if a.included and not e['included']:continue
                r=articles[e['article']]
                page=e['anchors'][0]['page']
                yield dict(id=e['entry'],article=e['article'],source=e['source'],kind=e['classification'],text=e['statement'],
                    note=e['scope'],where=e['location'],paper=r['directory']+'/paper.pdf#page='+str(page),
                    book='volumes/PTG-'+r['volume']+'.pdf#page='+str(r['pages'][0]+page-1))
        elif a.set=='questions':
            for e in load('evidence/public-questions.json'):
                yield dict(id=e['id'],article=' '.join(e['papers']),kind=e['kind'],source=e['source'],text=e['result'],
                           note=e['qualification'],where=e['url'],paper=' '.join(articles[k]['directory']+'/paper.pdf' for k in e['papers']))
        elif a.set=='lean':
            lookup={}
            for aid,items in load('evidence/by-article.json').items():
                for mod in items['lean']:lookup.setdefault(mod,[]).append(aid)
            for k,m in load('lean/modules.json')['modules'].items():
                yield dict(id=k,kind='Lean',source=m['module'],article=' '.join(lookup.get(k,[])),text=', '.join(m['checked_declarations']) or 'Declaration reporting in a downstream module.',
                           where=m['file'],evidence=m['log'])
        else:
            sources={r['key']:r for r in load('sources/catalogue.json')}
            for e in load('sources/reading-records.json'):
                s=sources[e['key']]
                art=next((q['id'] for q in articles.values() if q['volume']=='III' and q['key']==e['article']),'')
                yield dict(id=e['key'],kind=s['tier'],source=s['title'],article=art,text=e['note'],where=e['location'],reference=s['url'])
    hits=[]
    for e in rows():
        if a.article and a.article not in e['article'].split():continue
        if a.family is not None:
            if a.set=='questions':
                if e['id'] not in selected.get('records',[]):continue
            elif not members.intersection(e['article'].split()):continue
        if a.kind and a.kind.casefold()!=e['kind'].casefold():continue
        text=' '.join(str(t) for t in e.values()).casefold()
        if all(s.casefold() in text for s in a.query):hits.append(e)
    show=hits[:a.limit]
    if a.json:
        print(json.dumps({'total':len(hits),'results':show},indent=2,ensure_ascii=False))
        return
    for item in show:
        print(item['id'],'|',item['kind'],'|',item['source'])
        for k in ['text','note','where','paper','book','evidence','reference']:
            if k in item:print(textwrap.fill(item[k],width=100,initial_indent='  ',subsequent_indent='  ',break_long_words=False,break_on_hyphens=False))
        print()
    print(len(hits),'matches,',len(show),'shown')
if __name__=='__main__':
    if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(encoding='utf8')
    main()
