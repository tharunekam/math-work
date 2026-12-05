function isqrt(n){let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
function ins(a,w){const b=[1n];for(let i=1;i<a.length;i++)b.push(a[i]+w*a[i-1]);b.push(w*a.at(-1));return b;}
function mom(a,d){let z=a.at(-1);for(let i=a.length-2;i>=0;i--)z=a[i]+BigInt(d+i)*z;return z;}
function caseTest(p,K,gap,ord,R,maxNodes,maxExp) {
 const l=p+BigInt(gap);let P=1n;for(let i=p+1n;i<=l;i++)P*=i;const s=ord?p:l,t=ord?l-2n:p-2n;
 const x=K*l*(l-1n),b=P*p*(p-1n),r={nodes:0,max_index:R,unresolved:0,hits:0,zero_prefixes:0};
 function visit(e,S,T,a,c){
   if(r.unresolved)return;
   if(r.nodes>=maxNodes||e>maxExp){r.unresolved++;return;}
   r.nodes++;r.max_index=Math.max(r.max_index,e);
   const D=1n<<BigInt(e),A=ord?S:T,C=ord?T:S;
   const lo1=(p*D+A)*(p-1n),hi1=lo1+(p-1n)+D;
   const lo2=(l*D+C)*(l-1n),hi2=lo2+(l-1n)+D;
   if(x*lo1>b*hi2||b*lo2>x*hi1)return;
   // Exact normalized moment of the assigned prefix for total terminal order q.
   // Its sensitivity to any one further reciprocal is below 2/q.
   function intv(co,q){
      const k=co.length-1;
      let num=co.at(-1),den=num;
      for(let i=k-1;i>=0;i--)num=co[i]+(q-BigInt(k-1-i))*num;
      for(let i=0;i<k;i++)den*=q-BigInt(i);
      const low=num*q*D*(q-2n),dd=den*q*D*(q-2n);
      return [low,low+(q-1n)*den,dd];
   }
   const [sl,sh,sd]=intv(ord?a:c,p),[ll,lh,ld]=intv(ord?c:a,l);
   if(K*sl*ld>P*lh*sd||P*ll*sd>K*sh*ld)return;
   const diff=mom(a,1)-mom(c,3),n=BigInt(a.length-1),m=BigInt(c.length-1);
   if(!diff){if(n===s&&m===t)r.hits++;else r.zero_prefixes++;return;}
   const stop=(diff&-diff).toString(2).length-1;
   for(let j=e+1;j<=stop&&!r.unresolved;j++){
     if(j>maxExp){r.unresolved++;break;}
     const w=1n<<BigInt(j),z=S<<BigInt(j-e),v=T<<BigInt(j-e);
     if(j<stop){if(n<s&&m<t)visit(j,z+1n,v+1n,ins(a,w),ins(c,w));}
     else {if(n<s)visit(j,z+1n,v,ins(a,w),c);if(m<t)visit(j,z,v+1n,a,ins(c,w));}
   }
 }
 const M=1n<<BigInt(R);visit(R,1n,1n,[1n,M],[1n,M]);return r;
}

function binaryRoot(j,g) {
 const v=1n<<BigInt(j);let lo=1n<<BigInt(Math.floor(j/g)),hi=2n*lo;
 while(hi-lo>1n){const mid=(hi+lo)>>1n;if(mid**BigInt(g)<=v)lo=mid;else hi=mid;}
 return lo;
}
function run(k,N,cap,maxE){
 const g=2*k,limit=1n<<BigInt(N);
 const floors=Array.from({length:g},(_,r)=>binaryRoot(g*(N+2)+r,g));
 const out={k,N,phases:0,mod3:0,no_minimum:0,tests:[]};
 for(let J=1;J<g*(N+1);J++){
   if(J%g===0)continue;
   const p=(floors[J%g]>>BigInt(N+2-Math.floor(J/g)))-BigInt(k);
   if(p<BigInt(4*k*k)||p>limit||(p&1n)===0n)continue;
   const K=1n<<BigInt(J);let P=1n;for(let i=1;i<=g;i++)P*=p+BigInt(i);
   const delta=K>P?K-P:P-K,hi=K>P?K:P;
   if(!delta)throw Error('power collision');
   out.phases++;
   for(const ord of [true,false]){
     if((ord?p:p+BigInt(g))%3n===1n){out.mod3++;continue;}
     let count=0;
     for(let R=1;(p<<BigInt(R))*delta<2n*hi;R++){
       const r=caseTest(p,K,g,ord,R,cap,maxE);
       out.tests.push([J,Number(ord),R,r.nodes,r.max_index,r.unresolved,r.zero_prefixes,r.hits]);count++;
     }
     if(count===0)out.no_minimum++;
   }
 }
 return out;
}
module.exports={run,caseTest,binaryRoot};
if(require.main===module)console.log(JSON.stringify(run(...process.argv.slice(2).map(Number))));
