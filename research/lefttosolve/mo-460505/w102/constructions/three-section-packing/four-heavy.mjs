// Independent enumeration: pair-completion masks, then set packing
// by branching on the first uncovered exterior short before free lines.
const v=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3);
const enc=x=>x.reduce((s,t,i)=>s+((t%3+3)%3)*3**i,0);
const p=x=>Math.min(enc(x),enc(x.map(t=>-t)));
const P=Array.from({length:80},(_,i)=>i+1).filter(i=>p(v(i))===i);
const pair=(a,b)=>{let x=v(a),y=v(b);return [a,b,p(x.map((t,i)=>t+y[i])),p(x.map((t,i)=>t-y[i]))].sort((a,b)=>a-b)};
const L=[...new Map(P.flatMap((a,i)=>P.slice(i+1).map(b=>{let l=pair(a,b);return [l.join(','),l]}))).values()];
if(P.length!==40||L.length!==130)throw Error('universe');
const T=[1,3,9,27], ts=new Set(T);
const C=[];
function rec(s,choices){if(s.length===10){C.push(s);return}if(s.length+choices.length<10)return;
 for(let j=0;j<choices.length;j++){const a=choices[j];let bad=new Set(s.flatMap(b=>pair(a,b)));rec([...s,a],choices.slice(j+1).filter(b=>!bad.has(b)));}}
const bad=new Set(T.flatMap((a,i)=>T.slice(i+1).flatMap(b=>pair(a,b))));
rec(T,P.filter(a=>!bad.has(a)));
if(C.length!==24)throw Error('cap count '+C.length);
let impossible=0, nodes=0;
for(const s of C){const S=new Set(s), ext=s.filter(x=>!ts.has(x));const fs=l=>l.filter(x=>!S.has(x));
 const mandatory=L.filter(l=>l.filter(x=>ts.has(x)).length===2);
 if(mandatory.length!==6)throw Error('six secants');
 let used=new Set(mandatory.flatMap(fs));if(used.size!==12)throw Error('overlap');
 const rows=L.filter(l=>l.some(x=>ts.has(x))&&!fs(l).some(x=>used.has(x))).map(l=>({f:fs(l),e:l.find(x=>ext.includes(x))}));
 function free(r,n,u){++nodes;if(n<=0)return true;if(r.length<n||Math.floor((30-u.size)/2)<n)return false;
  for(let i=0;i<r.length;i++){let a=r[i];if(free(r.slice(i+1).filter(b=>!a.f.some(x=>b.f.includes(x))),n-1,new Set([...u,...a.f])))return true;}return false;}
 function cover(r,e,n,u){++nodes;if(e.length===0)return free(r,n,u);let a=e.reduce((x,y)=>r.filter(b=>b.e===x).length<=r.filter(b=>b.e===y).length?x:y);for(const row of r.filter(b=>b.e===a))if(cover(r.filter(b=>!row.f.some(x=>b.f.includes(x))),e.filter(x=>x!==a),n-1,new Set([...u,...row.f])))return true;return false;}
 if(cover(rows,ext,8,used))throw Error('counterexample');impossible++;
}
console.log(JSON.stringify({caps:C.length,impossible,nodes}));
