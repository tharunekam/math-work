async function capped(K,L,lower){const S=2**K,mask=S-1,far=2**(K-1),next=[new Uint32Array(S),new Uint32Array(S)],marks=new Uint32Array(S);for(let x=0;x<S;x++)for(let c=0;c<2;c++)next[c][x]=(((x<<1)|c)^(x|(x>>>1)))&mask;let stamp=0,operations=0;function tick(a,c){stamp++;const out=[];operations+=a.length;for(const x of a){const y=next[c][x],z=y^((x&far)?0:far);if(marks[y]!==stamp){marks[y]=stamp;out.push(y)}if(marks[z]!==stamp){marks[z]=stamp;out.push(z)}}return out}const base=[Array.from({length:S},(_,i)=>i)];for(let i=1;i<=L;i++)base.push(tick(base.at(-1),1));const fixed=tick(base.at(-1),1);if(fixed.length!==base[L].length)throw Error("Saturation failed");
 function rep(a,k){if(k===L)return base[L];while(k--)a=tick(a,1);return a}function value(a){const b=a[0]&1;return a.every(x=>(x&1)===b)?b:-1}
 const out=[],exceptions=[],non=[],hist={},coarse=new Map();let sets=0,covered=0,seen=0;
 for(let a=0;a<=L;a++){for(let b=0;b<=a;b++)for(let c=0;c<=a;c++){if(a===c&&a>b)continue;if(a+b+c+3<lower)continue;
 seen++;let current=base[a],ok=false;
 for(let k=1;k<=4;k++){let middle;if(k===1&&coarse.has(a+","+b))middle=coarse.get(a+","+b);else{middle=rep(tick(current,0),b);if(k===1)coarse.set(a+","+b,middle)}const end=rep(tick(middle,0),c),bits=[value(current),value(middle),value(end)];if(bits.every(q=>q>=0)){covered++;hist[k]=(hist[k]||0)+1;if(k>1)exceptions.push({gaps:[a,b,c],rounds:k,bits});ok=true;break}
 const newer=rep(tick(end,0),a);if(newer.length===current.length)break;current=newer}
 if(!ok)non.push([a,b,c]);
 }if(a%4===0)await new Promise(r=>setTimeout(r,0))}
 return{width:K,cap:L,saturation_size:fixed.length,lower,seen,covered,iterations:hist,multiple_cycles:exceptions,unresolved:non,operations};}

async function independentSparse(){const n=14,L=47,S=1<<n,trans=Array.from({length:4},()=>new Uint16Array(S)),bits=Array(n);
 for(let word=0;word<S;word++){for(let i=0;i<n;i++)bits[i]=Math.floor(word/2**i)%2;
  for(let center=0;center<2;center++)for(let outside=0;outside<2;outside++){let y=0;for(let i=0;i<n;i++){const l=i?bits[i-1]:center,r=i+1<n?bits[i+1]:outside;y+=2**i*(l^Number(Boolean(bits[i]||r)))}trans[2*center+outside][word]=y;
   const fast=((((word<<1)|center)^(word|((word+(outside*S))>>>1)))&(S-1));if(y!==fast)throw Error("Incorrect physical row");}}
 const masks=new Uint32Array(S);let generation=0;function map(rows,drive){const a=trans[2*drive],b=trans[2*drive+1],out=[];generation++;for(const x of rows){for(const v of [a[x],b[x]])if(masks[v]!==generation){masks[v]=generation;out.push(v)}}return out}
 const all=Array.from({length:S},(_,i)=>i),ordered=a=>a.slice().sort((x,y)=>x-y);
 const basic=[all];for(let t=0;t<L;t++)basic.push(map(basic.at(-1),1));const saturated=basic[L];if(JSON.stringify(ordered(saturated))!==JSON.stringify(ordered(map(saturated,1))))throw Error("Unstable cap");
 const groups=new Set();let raw=0;for(let x=0;x<=L;x++)for(let y=0;y<=L;y++)for(let z=0;z<=L;z++)if(x+y+z+3>=48){raw++;const code=Math.max(x*4096+y*64+z,y*4096+z*64+x,z*4096+x*64+y);groups.add(code)}
 const memo=new Map();function evolve(a,run){if(run===L)return saturated;let v=map(a,0);for(let i=0;i<run;i++)v=map(v,1);return v}function observed(a){let values=0;for(const x of a)values|=1<<(x&1);return values===1?0:values===2?1:-1}
 let total=0,twice=0;const witness=[],card=[];let hash=2166136261;
 for(const code of [...groups].sort((a,b)=>a-b)){const x=code>>>12,y=(code>>>6)&63,z=code&63;let s=basic[x];const ident=x*64+y;let ok=false;
  for(let i=1;i<=2;i++){let v;if(i===1&&memo.has(ident))v=memo.get(ident);else{v=evolve(s,y);if(i===1)memo.set(ident,v)}const w=evolve(v,z),p=[observed(s),observed(v),observed(w)];if(p.every(q=>q>=0)){total++;if(i===2){twice++;witness.push([[x,y,z],p]);}for(const k of [x,y,z,i,...p])hash=Math.imul(hash^k,16777619)>>>0;ok=true;break}s=evolve(w,x)}
  if(!ok)throw Error("Unresolved capped triple "+code);if(total%2048===0)await new Promise(r=>setTimeout(r,0));}
 return{width:n,cap:L,cap_rows:ordered(saturated),raw_ordered_parameters:raw,rotation_classes:groups.size,verified:total,first_pass:total-twice,second_pass:twice,exceptions:witness,table_fingerprint_fnv32:hash.toString(16).padStart(8,"0"),point_rule_checks:4*S*n,root_proved:false,kernel_verified:false}}

function few(gapsCount,K,L){const S=2**K,ms=S-1,F=2**(K-1);const next=Array.from({length:2},(_,c)=>Uint32Array.from({length:S},(_,x)=>(((x<<1)|c)^(x|(x>>>1)))&ms)),marks=new Uint32Array(S);let key=0;function tick(a,c){key++;const out=[];for(const x of a){let y=next[c][x];if(marks[y]!==key){out.push(y);marks[y]=key}if(!(x&F)){y^=F;if(marks[y]!==key){out.push(y);marks[y]=key}}}return out}const bu=[Array.from({length:S},(_,i)=>i)];for(let i=0;i<L;i++)bu.push(tick(bu.at(-1),1));const cap=bu[L];function black(s,t){if(t===L)return cap;while(t--)s=tick(s,1);return s}function solve(g){let x=bu[g[0]];for(let i=0;i<4;i++){let y=x;const bits=[];for(let j=0;j<g.length;j++){const v=y[0]&1;bits.push(y.every(z=>(z&1)===v)?v:-1);y=black(tick(y,0),g[(j+1)%g.length])}if(!bits.includes(-1))return true;if(y.length===x.length)break;x=y}return false}const fails=[];for(let a=0;a<=L;a++){if(gapsCount===1){if(!solve([a]))fails.push([a])}else for(let b=0;b<=a;b++)if(!solve([a,b]))fails.push([a,b])}return{fails,maximum:Math.max(...fails.map(q=>q.reduce((a,b)=>a+b,0)+q.length))}}

const a=await capped(14,47,48),b=await independentSparse();
if(a.covered!==31481||a.unresolved.length||a.seen!==b.rotation_classes||b.table_fingerprint_fnv32!=="de5836b4")throw Error("Independent sparse replay disagreed");
const small=[few(1,14,47),few(2,14,47)];
if(small[0].maximum!==9||small[1].maximum!==23)throw Error("One/two-white result changed");
console.log(JSON.stringify({main:a,independent:b,fewer:small,kernel_verified:false,root_proved:false},null,2));
