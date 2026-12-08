import {localGraph,fastPalettes} from './nine-hue-bitset.mjs';
function classifyResidual(P){
 const feasible=[],attrs=[];fastPalettes('tangent',[0,0],21,[1,2,4],[P],(_,ps)=>feasible.push(ps));
 const coordinates=t=>[t%7,(t/49|0)%7,(t%49/7|0),t/343|0], pack=([x,y,u,v])=>x+7*u+49*y+343*v;
 const add=(p,q)=>pack(coordinates(p).map((t,i)=>(t+coordinates(q)[i])%7));
 const digit=t=>t%7+7*((t/49|0)%7);
 const supers=feasible.map(ps=>{const set=new Set(ps),v=ps.find(q=>digit(q)&&ps.every(t=>set.has(add(t,q))));if(v===undefined)throw Error('missing three-line subgroup');
 const V=Array.from({length:7},(_,k)=>pack(coordinates(v).map(x=>k*x%7))),left=new Set(ps),starts=[];
 while(left.size){const a=[...left][0];starts.push(a);for(const z of V)if(!left.delete(add(a,z)))throw Error('incomplete coset');}
 const dd=new Set(ps.map(digit));if(dd.size!==21||starts.length!==3)throw Error('noninjective chart');
 attrs.push({points:ps,step:v,starts});return set;});
 const g=localGraph('tangent'),freq={};let smaller=0;
 fastPalettes('tangent',[0,0],18,[1,2,4],[P],(_,ps)=>{const cover=supers.filter(S=>ps.every(t=>S.has(t)));if(cover.length!==1)throw Error('uncovered clique');
 const counts=new Uint8Array(49);for(let i=0;i<ps.length;i++)for(let j=0;j<i;j++)counts[g.table[ps[i]][ps[j]]]++;
 const least=Math.min(...P.map(h=>counts[h]));if(!least)throw Error('a lift code does not identify a true hue');freq[least]=(freq[least]||0)+1;smaller++;});
 if(smaller!==7752||feasible.length!==8)throw Error('incomplete second digit census');return {palette:P,smaller,freq,attrs};
}
const blocks={};for(const key of ['123','124','125','134']){const U=Array.from(key,Number);blocks[key]=['ring','tangent'].map(mode=>fastPalettes(mode,[0,49],18,U));}
if(Object.values(blocks).flat().map(x=>x.stats.passing).join()!=='0,0,0,1,0,0,0,0')throw Error('unexpected chart');
const exceptional=classifyResidual(blocks['124'][1].examples[0].palette);
console.log(JSON.stringify({blocks,exceptional},null,2));
