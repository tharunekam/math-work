// node prime_multiplier_polynomial_audit.js
function audit(){
 const mod=(x,p)=>((x%p)+p)%p,assert=(x,m)=>{if(!x)throw Error(m)};
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function degree(v,p){v=v.map(x=>mod(x,p));let d=0;for(;d<p;d++){const w=v.map((x,i)=>mod(v[(i+1)%p]-x,p));if(w.every(x=>x===0))return d;v=w}throw Error("degree")}
 function check(A,p,H,k,counts){const h=H.length;const c=H.map(s=>Array.from({length:p},(_,t)=>A.reduce((z,row,y)=>z+A[mod(t+s*y,p)][y],0)));
   for(let a=0;a<h;a++){const s=H[a],cs=c[a];assert(cs.reduce((x,y)=>x+y,0)===p*k,"line sum");assert(cs.every(x=>x>=0&&x<=p),"binary line range");let d=degree(cs,p);assert(d<=h-2,"line polynomial degree");counts.polynomial_checks++;if(d){counts.nonconstant_polynomials++;const f=new Map;for(const x of cs)f.set(x%p,(f.get(x%p)||0)+1);assert([...f.values()].every(x=>x<=d),"root bound");assert(p<=d*(2*k+1),"mean bound");if(p===d*(2*k+1))counts.sharp_mean++}
     const si=H.findIndex(t=>t*s%p===1);for(let t=0;t<p;t++)assert(cs[t]===c[si][mod(-H[si]*t,p)],"reciprocal slopes");
   }
   for(let x=0;x<p;x++)for(let y=0;y<p;y++){const s=H.reduce((z,a,i)=>z+c[i][mod(x-a*y,p)],0);assert(s-(h-1)*k===p*A[x][y],"line reconstruction");counts.reconstruction_checks++}
   if(A.every((r,i)=>!r[i])){
     counts.hollow_controls++;
     for(let j=1;j<h;j++){const s=H[j];for(const t of c[j])assert((s===p-1?t:2*t)<=(h-1)*k,"reciprocal capacity")}
     for(const v of c[0])if(v>0){assert(2*(p-v)<=(h-1)*(h-2)*k,"translation lower");counts.nonempty_translation_checks++}
     if(p>(h-2)*(2*k+1))assert(A.every((r,i)=>r.every((x,j)=>x===A[0][mod(j-i,p)])),"circulant conclusion");
   }
 }
 const counts={actual_binary_cayley_graphs:0,actual_C4_free:0,actual_nonempty_C4_free:0,nontrivial_stabilizers:0,carry_binary_controls:0,hollow_controls:0,polynomial_checks:0,nonconstant_polynomials:0,sharp_mean:0,reconstruction_checks:0,nonempty_translation_checks:0,integer_budget_checks:0};
 let seed=552,rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(const p of [5,7,11,13,17,19,23,29,31]){
   const m=(p-1)/2,lim=p<=17?2**m:80;
   for(let it=0;it<lim;it++){const mask=p<=17?it:rand(2**m),S=new Set;for(let a=1;a<=m;a++)if(mask&(1<<(a-1))){S.add(a);S.add(p-a)}const k=S.size;
     const g=Array(p).fill(0);for(const a of S)for(const b of S)g[mod(a-b,p)]++;
     const H=Array.from({length:p-1},(_,i)=>i+1).filter(s=>g.every((v,t)=>v===g[s*t%p]));
     const A=Array.from({length:p},(_,x)=>Array.from({length:p},(_,y)=>+S.has(mod(x-y,p))));
     counts.actual_binary_cayley_graphs++;if(H.length>2)counts.nontrivial_stabilizers++;
     if(g.slice(1).every(x=>x<=1)){counts.actual_C4_free++;if(k){counts.actual_nonempty_C4_free++;assert(k<=2,"C4-free Cayley")}}
     check(A,p,H,k,counts);
   }
 }
 // Binary symmetric carry matrices with loops.  Their integer line counts
 // are genuinely nonconstant degree-one functions, and the mean bound is sharp.
 for(const p of [5,13,17,29,37,41,53,61]){
   let s=2;while(s*s%p!==p-1)s++;
   const H=[1,p-1,s,p-s],k=(p-1)/2;
   for(let a=1;a<=Math.min(7,p-1);a++){
     const c=[()=>k,t=>mod((s-1)*a*t,p),t=>mod(a*t+k,p),t=>mod(-s*a*t+k,p)];
     const A=Array.from({length:p},(_,x)=>Array.from({length:p},(_,y)=>(H.reduce((z,b,i)=>z+c[i](mod(x-b*y,p)),0)-3*k)/p));
     assert(A.every((r,i)=>r.every((v,j)=>(v===0||v===1)&&v===A[j][i])&&r.reduce((x,y)=>x+y,0)===k),"carry binary symmetric regular");assert(A.some((r,i)=>r[i]),"loop control");
     counts.carry_binary_controls++;check(A,p,H,k,counts);
   }
 }
 for(let p=1;p<=250;p++)for(let d=1;d<=30;d++){let q=Math.floor(p/d),r=p%d,v=d*q*(q-1)+2*r*q;assert(d*v-p*(p-d)===r*(d-r),"sorted remainder identity");counts.integer_budget_checks++}
 const X=1000000,sieve=new Uint8Array(X+1);sieve.fill(1);sieve[0]=sieve[1]=0;for(let p=2;p*p<=X;p++)if(sieve[p])for(let j=p*p;j<=X;j+=p)sieve[j]=0;
 const prime_screen=[];
 for(const c of [0,1,2,3,5,10,20]){let eligible=0,surviving=0,largestK=0,example=[];for(let p=3;p<=X;p+=2)if(sieve[p]){
   let k=2*Math.floor((Math.floor(Math.sqrt(p))-c-1)/2);if(k<4)continue;eligible++;largestK=Math.max(k,largestK);
   assert((k+c+1)**2<=p&&p<(k+c+3)**2,"exact band");
   const h=gcd(p-1,k*(k-1));if(p<=(h-2)*(2*k+1)){surviving++;if(example.length<8)example.push({p,k,h});}
 }prime_screen.push({offset:c,eligible_prime_orders:eligible,excluded_by_divisor_screen:eligible-surviving,surviving_necessary_arithmetic:surviving,largest_k:largestK,first_surviving:example})}
 return {scope:"Integer line identities, exact finite differences over prime fields, actual Cayley graphs, and binary symmetric nonhollow carry matrices. Prime divisor screen is necessary only, not graph existence. No full Ramsey result.",counts,prime_screen};
}
const r=audit();if(JSON.stringify(r)!==JSON.stringify(audit()))throw Error('not deterministic');r.repeat_byte_identical=true;console.log(JSON.stringify(r,null,2));
