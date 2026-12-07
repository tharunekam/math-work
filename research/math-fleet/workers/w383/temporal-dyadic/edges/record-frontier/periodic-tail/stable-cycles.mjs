function certificate(p){
 const P=BigInt(p),full=(1n<<P)-1n,alt=full/3n*2n;
 function canonical(a,b){let best=(a<<P)|b,sa=a,sb=b,q=0,aa=a,bb=b;
  for(let i=1;i<p;i++){aa=(aa>>1n)|((aa&1n)<<(P-1n));bb=(bb>>1n)|((bb&1n)<<(P-1n));if(aa===a&&bb===b)break;
   let x=(aa<<P)|bb;if(x<best){best=x;sa=aa;sb=bb;q=i;}}
  return [best,sa,sb,q];}
 const ids=new Map(),st=[],ar=[];
 function put(a,b){const [key,aa,bb,q]=canonical(a,b);let i=ids.get(key);
  if(i===undefined){i=st.length;ids.set(key,i);st.push([aa,bb]);}return [i,q];}
 const [at,q]=put(alt,alt);
 for(let i=0;i<st.length;i++){const [a,b]=st[i];let f=a|b,v=0n,par=0n;
  for(let t=0n;t<P;t++){v|=par<<t;par^=(f>>t)&1n;}
  ar[i]=par?[]:[put(b,v),put(b,v^full)];
 }
 const back=st.map(()=>[]),rem=ar.map(a=>a.length),order=[];
 for(let i=0;i<st.length;i++){for(const [to] of ar[i])back[to].push(i);if(rem[i]===0)order.push(i);}
 for(let h=0;h<order.length;h++)for(const v of back[order[h]])if(--rem[v]===0)order.push(v);
 if(order.length!==st.length)throw Error('non-checker cycle at p='+p);
 const newID=[];order.forEach((v,i)=>newID[v]=i);
 const rankMin=[],rankMax=[],counts=[];
 const rows=order.map((v,i)=>{const [a,b]=st[v],uses=ar[v].map(([to,s])=>[newID[to],s]);
  const low=uses.length?Math.min(...uses.map(([to])=>rankMin[to]))+1:1;
  const hi=uses.length?Math.max(...uses.map(([to])=>rankMax[to]))+1:1;
  rankMin[i]=low;rankMax[i]=hi;
  if(!uses.length){counts[i]=[1n];}else{
   const l=counts[uses[0][0]],r=counts[uses[1][0]],z=[0n];
   for(let k=0;k<Math.max(l.length,r.length);k++)z.push((l[k]||0n)+(r[k]||0n));counts[i]=z;
  }
  return [a.toString(16),b.toString(16),low,hi,...uses.flat()];
 });
 const j=newID[at],hist=counts[j],den=1n<<BigInt(hist.length-1),sum=hist.reduce((v,c,i)=>v+(c<<BigInt(hist.length-1-i)),0n);
 if(sum!==den)throw Error('Kraft');
 return {p,start:j,start_rotate_right:q,rows,offset_histogram:hist.map(String),expect_numerator:String(hist.reduce((v,c,i)=>v+(BigInt(i+1)*c<<BigInt(hist.length-1-i)),0n)),expect_denominator:String(den)};
}
function direct_counts(N,p){const mod=2**N,mask=mod-1;let fixed=0,odd=0;for(let x=0;x<mod;x++){let y=x;for(let t=0;t<p;t++){y=(y^((y<<1)|(y<<2)))&mask;}if(y===x){fixed++;if(x%2)odd++;}}return {fixed,odd};}
for(const p of [2,4,8,16,32,64]){const c=certificate(p),leaf=c.offset_histogram.map(BigInt),level=[];let z=1n;for(const y of leaf){level.push(z);z=2n*(z-y);}if(z!==0n)throw Error("unterminated");const O=N=>N===1?1n:2n+2n*level.slice(0,Math.max(0,N-2)).reduce((u,v)=>u+v,0n);let all=1n;const h=leaf.length+2;for(let N=1;N<=Math.max(h,17);N++){all+=O(N);if(N<=17){const w=direct_counts(N,p);if(BigInt(w.fixed)!==all||BigInt(w.odd)!==O(N))throw Error("modular mismatch");}if(N===h)console.log(p,h,String(O(h)),String(all-BigInt(h)*O(h)));}}
