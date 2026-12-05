"""Replay exhaustive signed native-host alternatives for a prescribed prefix."""
import argparse
import base64
from hashlib import sha256
import json
from pathlib import Path
import runpy

def need(ok, message):
    if not ok:
        raise ValueError(message)

def load(path):
    return json.loads(Path(path).read_bytes())

def run(a):
    p=load(a.proof); b=load(a.baseline); old=load(a.previous); geometry=runpy.run_path(a.geometry)
    add,neg,rep=geometry['add'],geometry['negative'],geometry['rep']; sub=lambda x,y:add(x,neg[y])
    support=p['compulsory_third']; sign=lambda x: x['cells']
    C=b['coordinate_catalogue']; occupied,native=geometry['initial'](C); t,arms,line=native[support]
    bits=base64.b64decode(b['previous_rows_by_support'][support]['survivor_bitmap'])
    skip={row['id']for row in b['exclusions_from_cap']if row['i']==support}|set(old['excluded_signed_row_ids'])
    avail={i:(set(short),dict(cells)) for i,(short,cells) in enumerate(geometry['placements'](t,arms,line,occupied),1)
           if bits[(i-1)//8]&(1<<((i-1)%8)) and i not in skip}
    need(len(avail)==old['remaining_on_support'],'canonical signed native domain')
    pair=Path(a.pair).read_bytes(); child=Path(a.child).read_bytes() if a.child!='none' else None; cube=Path(a.cube).read_bytes()
    need(len(pair)==2187*3481 and sha256(pair).hexdigest()==p['pair_ledger_sha256'],'wrong two-host flags')
    need(sha256(cube).hexdigest()==p['absolute_global'],'wrong signed mask')
    known={1:0}
    for s,arms,line in native:known.update((d,s)for d in arms)
    models=p['prefix_signed_tables'];fixed=[dict(sign(h))for h in models]
    def check_table(h):
        sid=h['support']; ct,ca,cl=native[sid]; ident=h['id']
        pair=next((packed for n,packed in enumerate(geometry['placements'](ct,ca,cl,occupied),1) if n==ident),None)
        need(pair is not None,'unknown canonical row')
        short,cells=pair; need(dict(cells)==dict(h['cells']) and set(short)==set(h['short']) and set(h['space'])==set(dict(cells)),'bad signed geometric table')
    for h in models:check_table(h)
    need(len({h['support'] for h in models})==len(models) and support not in {h['support'] for h in models},'duplicate support')
    for h in fixed:known.update(h)
    fact=lambda f,x:pair[2187*f+x]
    seen=set(); reasons={}
    for idx,reason in p['every_direct_row_witness']:
        need(idx in avail and idx not in seen,'unrecognized or duplicate row')
        seen.add(idx);short,tab=avail[idx];kind,*why=reason;reasons[kind]=reasons.get(kind,0)+1
        if kind=='nonshort_intersection':
            i,d=why;need(set(fixed[i])!=set(tab) and d in fixed[i] and d in tab and (tab[d]!=0 or fixed[i][d]!=0),'common nonshort')
        elif kind=='two_axes_intersection':
            i,*xs=why;need(set(fixed[i])!=set(tab) and len(set(xs))>=2 and all(x in fixed[i]and x in tab for x in xs),'independent common points')
        elif kind=='forbidden_signed_cell':
            d,t,f,x,y,z=why;need(tab.get(d)==t and x!=y and fact(f,x)==fact(f,y)==1 and fact(f,z)==2,'physical line incidences')
            need(z==sub(t,add(x,y)) and rep[sub(x,y)] in {d,rep[add(d,t)],rep[sub(d,t)]},'same signed orbit')
        elif kind=='three_collinear_shorts':
            sh={1}|short|{d for h in models for d in h['short']}
            for u,v in b['equivalences']:
                if u in sh or v in sh:sh.update((u,v))
            x,y,z=why;need({x,y,z}<=sh and len({x,y,z})==3 and z in (rep[add(x,y)],rep[sub(x,y)]),'projective cap')
        else:raise ValueError(kind)
    need(set(avail)-seen==set(p['surviving_direct_screen']) and reasons==p['directly_excluded_by_type'],'alternative coverage')
    hspace={h['support']:{0}|{d for d,_ in h['cells']}|{neg[d]for d,_ in h['cells']}for h in models}
    total=0
    for row in p['first_two_remaining_pencil_proofs']['rows']:
        idx=row['id'];short,tab=avail[idx];need(idx not in seen,'duplicate pencil proof');seen.add(idx)
        D=dict(known); D.update(tab);space={**hspace,support:{0}|set(tab)|{neg[d]for d in tab}}
        r=row['rejection'];L=r['line'];need(len(set(L))==3 and D[rep[sub(L[0],L[1])]]==add(add(*L[:2]),L[2])==r['sum'],'invalid pencil line')
        components={}
        def root(i):
            while i in components:i=components[i]
            return i
        for x,z,step in r['steps']:
            need(x not in L and z not in L,'line point in outside component');kind,*args=step
            if kind in ('at_line','same_plane_pair'):
                y,val=args;need(x!=y and D.get(rep[sub(x,y)])==val==add(add(x,y),z),'signed join')
                need(y in L if kind=='at_line' else y not in L and root(x)==root(y),'pencil block precondition')
            elif kind=='fragment':
                f,s=args;need(f!=2 and sum(fact(f,sub(q,s))==1 for q in L)>=2 and fact(f,sub(x,s))==fact(f,sub(z,s))==1,'fragment')
            elif kind=='vector_host':
                H=space[args[0]];need(set(L)|{x,z}<=H,'vector plane')
            else:raise ValueError(kind)
            i,j=root(x),root(z)
            if i!=j:components[i]=j
            total+=1
        if r.get('mode')=='pencil_class_opposite_memberships':
            f,s=r['owner']; x,y=r['members']
            need(f!=2 and sum(fact(f,sub(q,s))==1 for q in L)>=2,'pencil owner')
            need(x not in L and y not in L and root(x)==root(y) and {fact(f,sub(x,s)),fact(f,sub(y,s))}=={1,2},'opposite membership')
        else:
            Q=set(r['component']);need(len(Q)>24 and Q.isdisjoint(L)and len({root(x) for x in Q})==1,'capacity')
    q=p.get('third_remaining_incidence_ledger')
    if q:
        need(child is not None and len(child)==2187*3481 and sha256(child).hexdigest()==q['physical_sha256'],'wrong child flags')
        idx=q['model']['id'];check_table(q['model']);need(idx not in seen,'duplicate triple proof');seen.add(idx)
        w=q['w']; f,g=w['f'],w['g'];s=w['plane_translation'];X,Y=w['shared_in_f'],w['shared_in_g']
        for f0,points,status in q['lits']:
            need(all(child[2187*f0+x]==status for x in points),'wrong physical label')
        need([add(x,s)for x in X]==Y and all(child[f*2187+x]==1 and child[g*2187+y]==1 for x,y in zip(X,Y)),'overlapping planes')
        fp,x=divmod(w['positive'],2187);fg,y=divmod(w['exterior'],2187)
        need(child[w['positive']]==1 and child[w['exterior']]==2 and ((fp==f and fg==g and add(x,s)==y)or(fp==g and fg==f and add(y,s)==x)),'opposite point')
        d,t=q['nl']['absolute_negative'];k=d*2187+t
        need(t==add(add(*X[:2]),X[2]) and d in {rep[sub(x,y)] for x in X for y in X if x!=y}and cube[k//8]&(1<<(k%8)),'noncollinearity')
    need(seen==set(avail),'signed list not covered')
    return {'signed_hosts_verified':len(seen),'initial_rejections':reasons,'pencil_proofs':len(p['first_two_remaining_pencil_proofs']['rows']),'explicit_pencil_steps':total,'translated_plane_conflict':bool(q),'survivors':0}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ['proof','baseline','previous','geometry','pair','child','cube']:parser.add_argument(arg)
    print(json.dumps(run(parser.parse_args()),sort_keys=True))
