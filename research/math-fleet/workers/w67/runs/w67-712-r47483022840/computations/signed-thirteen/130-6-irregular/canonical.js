function canonical(P){
 const {R,H}=P,n=R.length,pc=x=>{let k=0;for(;x;x&=x-1)k++;return k;},holes=Array.from({length:n},()=>[]),kin=R.map((_,v)=>R.reduce((s,x)=>s+(x>>v&1),0));
 for(const m of H){const e=Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1);for(const i of e)holes[i].push(e.filter(j=>j!==i));}
 function colors(keys){const list=[...new Set(keys)].sort();return keys.map(v=>list.indexOf(v));}
 function refine(c){for(;;){let k=1+Math.max(...c);const next=colors(R.map((row,i)=>{const O=Array(k).fill(0),I=Array(k).fill(0);for(let j=0;j<n;j++){if(row>>j&1)O[c[j]]++;if(R[j]>>i&1)I[c[j]]++;}const ht=holes[i].map(([a,b])=>[c[a],c[b]].sort((p,q)=>p-q).join(':')).sort();return JSON.stringify([c[i],O,I,ht]);}));if(new Set(next).size===k)return next;c=next;}}
 function search(c){c=refine(c);let cl=Array.from({length:Math.max(...c)+1},()=>[]);c.forEach((v,i)=>cl[v].push(i));const amb=cl.filter(g=>g.length>1).sort((a,b)=>a.length-b.length)[0];if(!amb){const ori=cl.map(a=>a[0]);function relabel(m){return ori.reduce((s,j,i)=>s+((m>>j&1)<<i),0);}const rows=ori.map(t=>relabel(R[t])),h=H.map(relabel).sort((a,b)=>a-b);return JSON.stringify([rows,h]);}
 let best=null;for(let v of amb){const nc=c.slice();nc[v]=cl.length;const z=search(nc);if(best===null||z<best)best=z;}return best;}
 return search(colors(R.map((r,i)=>[pc(r),kin[i],holes[i].length].join('/'))));}
module.exports=canonical;
