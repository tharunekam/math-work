"use strict";
function replay(){
const ck=(x,s)=>{if(!x)throw Error(s)},pc=x=>{let z=0;while(x){x&=x-1;z++}return z};let chains=[[0]],o={schema:1,dimensions:[],horizontal_faces:0,mixed_faces:0,capacity_checks:0,path_witnesses:0,literal_repairs:0,literal_faces:0};
for(let m=1;m<=12;m++){
let next=[];for(const c of chains){let a=1<<(m-1);next.push([...c,c[c.length-1]|a]);if(c.length>1)next.push(c.slice(0,-1).map(x=>x|a))}chains=next;
if(m%2)continue;let K=1<<m,n=m+1,C=chains.length,L=[new Set(),new Set()],T=new Set(),all=new Set(),chainEdges=new Set(),singles=0;const key=(x,y)=>{let d=x^y;ck(pc(d)===1,"site edge");return Math.min(x,y)*m+Math.log2(d)};
for(const c of chains){ck(c.length%2===1&&pc(c[0])+pc(c[c.length-1])===m,"symmetric chain");if(c.length===1)singles++;for(let j=0;j<c.length;j++){ck(!all.has(c[j]),"partition");all.add(c[j]);if(j%2===0)T.add(c[j]);if(j+1<c.length){ck((c[j]&c[j+1])===c[j]&&pc(c[j]^c[j+1])===1,"monotone");let e=key(c[j],c[j+1]);chainEdges.add(e);if(j+2<c.length)L[0].add(e);if(j>0)L[1].add(e)}}}
ck(all.size===K&&T.size===(K+C)/2&&chainEdges.size===K-C,"chain count");
let diff=[...L[0]].filter(e=>!L[1].has(e)).length+[...L[1]].filter(e=>!L[0].has(e)).length;ck(diff===2*(C-singles)&&L[0].size===K-2*C+singles&&L[0].size===L[1].size,"edit count");
let matchingSupport=[new Set(),new Set()],edgeCount=[];
const eid=(x,j)=>(x&~(1<<j))*n+j;
function physical(s,t=T,omit=-1){let out=new Set();for(let x=0;x<K;x++)for(let j=0;j<m;j++)if(!(x>>j&1)){let e=x*m+j,a=pc(x)%2,base=eid(x|(a*K),j);out.add(base);if(L[s].has(e))out.add(eid(x|((1-a)*K),j))}for(const x of t)out.add(eid(x,m));if(omit>=0)ck(out.delete(omit),"literal omit");return out}
function countFaces(g,literal=false){let hist=[0,0,0,0,0];for(let x=0;x<2*K;x++)for(let j=0;j<n;j++)if(!(x>>j&1))for(let k=j+1;k<n;k++)if(!(x>>k&1)){let a=[eid(x,j),eid(x^(1<<k),j),eid(x,k),eid(x^(1<<j),k)].reduce((z,e)=>z+Number(g.has(e)),0);ck(a>0&&a<4,"covered square-free");hist[a]++;if(literal)o.literal_faces++;else if(k===m)o.mixed_faces++;else{o.horizontal_faces++;ck(a>=2,"horizontal singleton")}}return hist}
for(let s=0;s<2;s++){let g=physical(s);edgeCount[s]=g.size;countFaces(g);for(let x=0;x<K;x++)for(let j=0;j<m;j++)if(!(x>>j&1)){let e=x*m+j,a=g.has(eid(x,j)),b=g.has(eid(x|K,j));ck(a||b,"no Z");ck((a&&b)===L[s].has(e),"L classification");if(a&&b)ck(!(T.has(x)&&T.has(x^(1<<j))),"initial independent");o.capacity_checks++}
let count=0;
for(const c of chains){if(c.length===1)continue;let path=s===0?c.slice(0,-1):c.slice(1),iso=s===0?c[c.length-1]:c[0];let qn=path.length/2;for(let q=0;q<qn;q++){let t=new Set([iso]);for(let j=0;j<qn;j++){if(j<=q)t.add(path[2*j]);if(j>=q)t.add(path[2*j+1])}let conf=[];for(let j=0;j+1<path.length;j++)if(t.has(path[j])&&t.has(path[j+1]))conf.push(key(path[j],path[j+1]));ck(t.size===qn+2&&conf.length===1,"explicit one conflict");ck(c.length-t.size+1===qn,"local cut value");matchingSupport[s].add(conf[0]);o.path_witnesses++;if(m<=6){let tt=new Set(T);for(const x of c)tt.delete(x);for(const x of t)tt.add(x);let e=conf[0],x=Math.floor(e/m),j=e%m;for(let a=0;a<2;a++){let h=physical(s,tt,eid(x|a*K,j));ck(h.size===g.size,"neutral literal");countFaces(h,true);o.literal_repairs++}}}count+=qn}
ck(count===(K-C)/2&&matchingSupport[s].size===count,"matching count");ck(g.size===(m+1)*K/2+L[s].size+C/2,"actual edge count")
}
let union=new Set([...matchingSupport[0],...matchingSupport[1]]);ck(union.size===chainEdges.size&&[...union].every(e=>chainEdges.has(e)),"full chain union");let maxMatch=(K-C)/2,discard=union.size-maxMatch;ck(discard===(K-C)/2,"minimum discard");o.dimensions.push({m,sites:K,chains:C,singleton_chains:singles,physical_edits:diff,edges:edgeCount[0],union:union.size,minimum_discard:discard});
}
return o
}
console.log(JSON.stringify(replay(),null,2));
