// W102: exact complementary-slot test for two U-orbits using two signed labels.
// Node.js, no dependencies. Coordinates x+27y; each chain is t+3j+9h.
const assert=(p,s)=>{if(!p)throw Error(s)};
const mod=x=>(x%3+3)%3;
const decode=(x,n)=>Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3);
const encode=v=>v.reduceRight((a,b)=>3*a+mod(b),0);
function run(n,A0,same){
 const X=Array.from({length:3**n},(_,i)=>decode(i,n));
 const g=X.map(v=>encode([v[0],v[1]+v[0],v[2]+v[1],v[3],v[4]+v[3],...(n===6?[v[5]+v[4]]:[])]));
 const sub=(a,b)=>encode(X[a].map((x,i)=>x-X[b][i]));
 const neg=X.map(v=>encode(v.map(x=>-x)));
 const label=x=>X[x][0]+3*X[x][3];
 const proj=x=>encode([X[x][0],X[x][1],X[x][3],X[x][4]]);
 const slot=x=>Math.min(proj(x),proj(g[x]),proj(g[g[x]]));
 const O=[];for(let x=0;x<X.length;x++)if(label(x)&&x<g[x]&&x<g[g[x]])O.push([x,g[x],g[g[x]]]);
 const A=same?A0:A0.map(x=>{let v=decode(x,6);return encode([-v[3],-v[4],-v[5],v[0],v[1]])});
 const LA=new Set(A.map(label)),SA=new Set(A.map(slot));
 assert(LA.size===2&&SA.size===3,'A domain');
 const by=new Map();for(const o of O){const s=slot(o[0]);if(LA.has(label(o[0]))&&!SA.has(s)){if(!by.has(s))by.set(s,[]);by.get(s).push(o)}}
 const bins=[...by.values()];assert(bins.length===3&&bins.every(b=>b.length===(same?9:3)),'complement');
 function D(P){let S=new Set();for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){let x=sub(P[i],P[j]);S.add(Math.min(x,neg[x]))}return S}
 const DA=D(A);if(same)assert(DA.size===36,'A Sidon');
 let counts={tested:0,not_sidon:0,direction_collision:0,bad_correlation:0,pass:0};
 for(const x of bins[0])for(const y of bins[1])for(const z of bins[2]){
  const B=x.concat(y,z);counts.tested++;
  if(same){let DB=D(B);if(DB.size!==36){counts.not_sidon++;continue}if([...DB].some(d=>DA.has(d))){counts.direction_collision++;continue}}
  else {let h=new Uint8Array(X.length);for(let a of A)for(let b of B)h[sub(a,b)]++;if(h.some(c=>c!==0&&c!==1&&c!==3)){counts.bad_correlation++;continue}}
  counts.pass++;
 }
 return counts
}
const reps={4:[1,4,16,27,108,432,88,343,589],5:[1,4,16,27,108,432,91,337,592],7:[1,4,16,82,328,583,83,332,590]};
const results={};
for(const [c,A] of Object.entries(reps))results['same_'+c]=run(6,A,true);
results.distinct_7=run(5,reps[7],false);
assert(results.same_4.tested===729&&results.same_4.not_sidon===243&&results.same_4.direction_collision===486,'class4');
assert(results.same_5.tested===729&&results.same_5.not_sidon===243&&results.same_5.direction_collision===486,'class5');
assert(results.same_7.tested===729&&results.same_7.direction_collision===729,'class7');
assert(results.distinct_7.tested===27&&results.distinct_7.bad_correlation===27,'distinct');
assert(Object.values(results).every(r=>r.pass===0),'zero survivors');
console.log(JSON.stringify(results));
