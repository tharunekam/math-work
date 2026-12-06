import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function fullDual(root,path,weights,P,T,tree){
 const edge=P.graphs.find(g=>g.key===P.target).edges,D=15360,B=D*D/25,sum=x=>x.reduce((a,b)=>a+b,0),cost=(h,k)=>edge.reduce((s,[a,b])=>s+h[a]*k[b]+h[b]*k[a],0);
 let v=T.simplices[root].map(i=>P.vertices[i].map(x=>x*256)),node=tree;
 for(const s of path){if(!node.children)throw Error('path');const [i,j]=node.edge,m=v[i].map((a,k)=>(a+v[j][k])/2);if(!m.every(Number.isSafeInteger))throw Error('nonintegral point');v=v.slice();v[s==='0'?j:i]=m;node=node.children[+s];}
 if(node.children||node.policies)throw Error('wrong historical terminal');const pools=v.map(q=>{const all=new Map();for(let m=0;m<1024;m++){const h=q.map((w,i)=>m>>i&1?w:0),z=D/2-sum(h);if(z<0)continue;for(let i=0;i<10;i++)if(!(m>>i&1)&&q[i]>=z){h[i]=z;all.set(h.join(','),h.slice());h[i]=0;}}const a=[...all.values()],cs=a.map(h=>cost(h,h));if(Math.min(...cs)!==B)throw Error('endpoint lacks sharp lower bound');return a.filter((_,i)=>cs[i]===B);});
 const nb=pools.map(()=>[]),pair=[],mats=[];for(let i=0;i<10;i++)for(let j=0;j<=i;j++){pair.push([i,j]);const A=pools[i].map(h=>pools[j].map(q=>cost(h,q)));mats.push(A);if(i===j)continue;const q=A.flat();if(Math.min(...q)===B&&Math.max(...q)>B){const ok=A.map(r=>new Set(r.flatMap((c,k)=>c===B?[k]:[])));nb[i].push([j,ok]);nb[j].push([i,pools[j].map((_,k)=>new Set(ok.flatMap((s,z)=>s.has(k)?[z]:[])))]);}}
 const groups=[],done=new Set();for(let z=0;z<10;z++)if(!done.has(z)){const ids=[z];done.add(z);for(let q=0;q<ids.length;q++)for(const [j]of nb[ids[q]])if(!done.has(j)){done.add(j);ids.push(j);}const states=[],as={};function dfs(k){if(k===ids.length){states.push(ids.map(i=>as[i]));return}const i=ids[k];for(let c=0;c<pools[i].length;c++){if(nb[i].some(([j,ok])=>as[j]!==undefined&&!ok[c].has(as[j])))continue;as[i]=c;dfs(k+1);delete as[i];}}dfs(0);groups.push({ids,states});}
 if(weights.length!==55||!weights.every(w=>Number.isSafeInteger(w)&&w>=0)||sum(weights)===0)throw Error('dual shape');const terms=weights.flatMap((w,k)=>w?[[w,pair[k],mats[k]]]:[]),as=Array(10),level=B*sum(weights);let min=Infinity,vis=0;
 function enumerate(k){if(k===groups.length){let score=0;for(const [w,[i,j],mat]of terms)score+=w*mat[as[i]][as[j]];if(!Number.isSafeInteger(score))throw Error('overflow');min=Math.min(min,score);vis++;return}
 const g=groups[k];for(const s of g.states){g.ids.forEach((j,i)=>{as[j]=s[i]});enumerate(k+1);}}enumerate(0);if(min<=level)throw Error('dual fails');return {root,path,endpoint_optimal_selectors:pools.map(z=>z.length),component_state_counts:groups.map(g=>g.states.length),all_joint_assignments:vis,weight_sum:sum(weights),integer_threshold:level,minimum_integer_score:min,gap:min-level};}

function read(file,sha){const b=readFileSync(new URL(file,import.meta.url));if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error(file);return JSON.parse(b)}
const P=read('../polytope.json','147a8b576d5cbc480925b2a558ae83a712ed0213'),T=read('../triangulation.json','6d0564e4551d907108e911253a353e72c5e126cd');
const raw=read('../hosted-regions/root-508.json','c1b39b379d60bfc742d4d5c43ef74694cfa4a0f6')[508],cert=read('dyadic-508.json','99a27b962c0131008900d32ba516fbaa9f0fc7b0');
const check=cert.rows.map(row=>fullDual(508,row.path,row.weights,P,T,raw));
if(JSON.stringify(check)!==JSON.stringify(cert.checked))throw Error('receipt mismatch');
console.log(JSON.stringify(check,null,2));
