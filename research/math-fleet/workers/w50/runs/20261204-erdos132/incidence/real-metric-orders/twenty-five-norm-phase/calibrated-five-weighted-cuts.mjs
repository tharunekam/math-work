// Necessary simultaneous frequency inequalities on the calibrated triangle/rhombus five-palette.
const palette=[4,9,19,39,49],Q=(x,y)=>x*x+x*y+y*y,mod=x=>(x%5+5)%5;
function markedPairRows(){
 const rows={};
 for(const [kind,S] of [["T",[[0,0],[5,0],[0,5]]],["R",[[0,0],[5,0],[0,5],[5,5]]]]){
  const by=new Map();for(const a of palette)for(const b of palette)for(const c of palette){
   const u=a+25-b,v=a+25-c,X=2*u-v,Y=2*v-u;if(Q(X,Y)!==225*a)continue;
   if(X%15||Y%15)throw Error("nonintegral calibrated pin");const x=X/15,y=Y/15;
   const levels=S.map(([i,j])=>Q(x-i,y-j));if(levels.some(z=>!palette.includes(z)))continue;
   const key=mod(x)+5*mod(y);if(!by.has(key))by.set(key,[]);by.get(key).push({x,y,levels});
  }
  for(const G of by.values())for(let mask=1;mask<(1<<G.length);mask++){
   const sites=G.filter((_,i)=>mask>>i&1),w=sites.length,ds=sites.flatMap((v,i)=>sites.slice(0,i).map(p=>Q(v.x-p.x,v.y-p.y)));
   const short=ds.filter(z=>z===25).length,types=[String(w)];
   if(w===2&&short===1)types.push("2s");if(w===3&&short===3)types.push("T");
   if(w===4&&short===5&&ds.includes(75))types.push("R");
   const v=palette.map(h=>sites.reduce((a,p)=>a+p.levels.filter(z=>z===h).length,0));
   for(const t of types){const key=kind+t;(rows[key]??=new Map()).set(v.join(","),v);}
  }
 }
 return Object.fromEntries(Object.entries(rows).map(([k,V])=>[k,[...V.values()]]));
}
const rows=markedPairRows();
const tests=[];
for(let code=1;code<243;code++){
 const weights=Array.from({length:5},(_,i)=>Math.floor(code/3**i)%3);
 if(!weights.includes(1))continue;const max=Math.max(...weights),total=weights.reduce((a,b)=>a+b,0);
 const bounds={};for(const [key,V] of Object.entries(rows))bounds[key]=Math.max(...V.map(v=>v.reduce((a,b,i)=>a+b*weights[i],0)));
 tests.push({total,max,bounds});
}
export function paysCalibratedFive(pairs,freeMass,L){
 for(const {total,max,bounds} of tests){let cap=max*freeMass;
  for(const [key,count]of Object.entries(pairs)){if(!(key in bounds))return false;cap+=bounds[key]*count;}
  if(cap<total*L)return false;
 }return true;
}
if(process.argv[1]&&import.meta.url===(await import("node:url")).pathToFileURL(process.argv[1]).href)console.log(JSON.stringify({rows,linearBounds:tests.length},null,2));
