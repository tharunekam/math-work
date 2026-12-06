import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function audit(pkg,ledger,prior,C){
 const yes=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),dot=(a,b)=>a.reduce((s,x,j)=>s+BigInt(x)*BigInt(b[j]),0n),rr=n=>Array.from({length:n},(_,i)=>i);
 const certified=new Set(rr(1006).filter(i=>!Object.hasOwn(prior.witnesses,String(i))));yes(certified.size===947,'historic 947');
 const add=k=>{yes(Number.isInteger(k)&&!certified.has(k),'ledger overlap');certified.add(k)};
 for(const x of ledger.proper_leaf_cone_roots)add(x);for(const x of ledger.direct_newly_completed)add(x);for(const g of ledger.additional_whole_root_certificates)for(const x of g.roots)add(x);
 const ids=rr(1006).filter(i=>!certified.has(i));yes(certified.size===984&&ledger.total_computational_coverage===984&&same(ids,C.ids)&&ids.length===22,'exact 984 ledger');
 const V=pkg.poly.vertices,T=pkg.tri.simplices,F=pkg.facets,grp=pkg.actions;yes(same(C.actions,grp.slice(1))&&grp.length===4,'three actions');
 const edgeSet=new Set(pkg.poly.graphs.find(g=>g.key===pkg.poly.target).edges.map(e=>e.join(','))),verts=new Set(V.map(v=>v.join(',')));for(const g of C.actions){yes(same([...g].sort((a,b)=>a-b),rr(10)),'permutation');for(const e of edgeSet){const [u,v]=e.split(',').map(Number);yes(edgeSet.has([g[u],g[v]].sort((a,b)=>a-b).join(',')),'automorphism')}for(const v of V)yes(verts.has(g.map(j=>v[j]).join(',')),'capacity map')}
 const dependencies=[],stats={single:0,multi:0,witness:0,cut_columns:0,positive_rows:0};
 for(const id of ids){const rules=[];const list=C.table[id];yes(list.length===3,'actions');for(const [a,g]of C.actions.entries()){const P=T[id].map(k=>g.map(j=>V[k][j]));let mask=0;yes(list[a].length===ids.length,'domain');for(const [j,donor]of ids.entries()){
 const z=list[a][j],A=F[donor].map(r=>P.map(v=>dot(r,v)));if(typeof z==='object'&&z.w){yes(Array.isArray(z.w)&&z.w.length===10&&z.w.every(x=>Number.isSafeInteger(x)&&x>0),'positive barycentrics');for(const row of A){yes(dot(row,z.w)>0n,'intersection interior');stats.positive_rows++}mask|=1<<j;stats.witness++;continue}
 const terms=typeof z==='number'?[[z,'1']]:z.c;yes(terms.length>0&&terms.every(([i,w])=>Number.isInteger(i)&&i>=0&&i<10&&/^[1-9][0-9]*$/.test(w)),'dual terms');for(let i=0;i<10;i++){yes(terms.reduce((s,[k,w])=>s+A[k][i]*BigInt(w),0n)<=0n,'separation');stats.cut_columns++}if(terms.length===1)stats.single++;else stats.multi++}rules.push(mask)}dependencies.push(rules)}
 function close(m){let changed=true;while(changed){changed=false;for(let i=0;i<ids.length;i++)if(!(m>>i&1)&&dependencies[i].some(a=>(a&~m)===0)){m|=1<<i;changed=true}}return m}
 const auto=close(0),all=(1<<ids.length)-1,rest=rr(ids.length).filter(j=>!(auto>>j&1)),min=[];let trials=0;
 for(let size=0;!min.length&&size<=rest.length;size++){function rec(at,left,have,chosen){if(left===0){trials++;if(close(have)===all)min.push(chosen);return}for(let k=at;k+left<=rest.length;k++){const j=rest[k];rec(k+1,left-1,have|1<<j,[...chosen,ids[j]])}}rec(0,size,auto,[])}
 const idx=ids.map((id,i)=>({id,triggers:ids.filter((_,j)=>close(auto|1<<i)>>j&1&&!(auto>>j&1))})).filter(z=>z.triggers.length>1);return{base:984,remaining:ids.length,actual_pair_tests:ids.length**2*3,...stats,automatic:ids.filter((_,j)=>auto>>j&1),min_size:min[0].length,minimum_bases:min,subsets_tested:trials,single_seed_implications:idx}
}

function get(path,oid){const b=readFileSync(new URL(path,import.meta.url));if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==oid)throw Error('source mismatch '+path);return JSON.parse(b)}
const pkg={poly:get('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'),tri:get('../triangulation.json','6d0564e4551d907108e911253a353e72c5e126cd'),facets:get('../simplex-facet-forms.json','a237ba689b65acecc41546db4054c552ceeaf428'),actions:get('../symmetry-cover.json','c2b2e41b0fa9129d574473b3a656ee2cac879ec6').automorphisms};
const R=audit(pkg,get('base-984.json','5b781bc948fce6afab35d3c8fae8868aa2a2e74d'),get('../symmetry-947/certificate.json','cba5446b6e445ae3c72ac09f8dabbfb2d885b7d7'),get('incidence.json','043e2346dbbf7cbdbd936a624e5884271c86899d'));
if(JSON.stringify(R)!==JSON.stringify(get('receipt.json','85e7756a7eee4fed1e2caba923b3c19b190026a2')))throw Error('receipt disagreement');
console.log(JSON.stringify(R,null,2));
