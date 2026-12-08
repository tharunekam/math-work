function restrictedProgressions(k,Q=10000,phase=0) {
 const low=-38,cap=20+32*k+16,precision=BigInt(Math.max(256,Math.ceil(cap*0.8)+100)),M=1n<<precision,den=2n*M,S=BigInt(Q);
 function sqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
 const z=sqrt(5n*M*M),F=M+z;if(z*z>5n*M*M||(z+1n)**2n<=5n*M*M)throw Error("bad sqrt");
 const p=[[1n,0n]];
 for(let i=0;i<-low;i++){const [a,b]=p[0];p.unshift([b-a,a])}
 for(let i=0;i<cap;i++){const [a,b]=p.at(-1);p.push([b,a+b])}
 const pool=[[0n,0n],...p],set=new Set, labels=new Map;
 for(let i=0;i<pool.length;i++)for(let j=0;j<pool.length;j++){const s=i-1+low+phase,twoT=j-1+low+phase;if(j>0&&twoT%2!==0)continue;if(i>0&&j>0&&s%3===0&&twoT%6===0)continue;const [a,b]=pool[i],[c,d]=pool[j];const u=2n*b-a+c,v=2n*a+b+d;
   if((v<0n?-v:v)*S>=den)throw Error("field underresolution");
   const num=S*(den*u+F*v);const cell=num>=0n?num/den:-((-num+den-1n)/den);set.add(cell); if(!labels.has(cell))labels.set(cell,[]);labels.get(cell).push([i===0?null:i-1+low,j===0?null:j-1+low])}
 const arr=[...set].sort((a,b)=>a<b?-1:1),L=k-1,LL=BigInt(L);
 const rangeLo=5n*S*LL-8n,rangeHi=(81n*S*LL)/10n+8n;
 const min=(a)=>{let p=0,q=arr.length;while(p<q){const i=(p+q)>>>1;if(arr[i]<a)p=i+1;else q=i}return p};
 let candidates=0;const hist=Array(k).fill(0),wits=[];let good=0;
 for(const y of arr){
   const l=min(y+rangeLo),u=min(y+rangeHi+1n);
   for(let j=l;j<u;j++){const diff=arr[j]-y;candidates++;let pass=true;
     for(let t=1;t<L;t++){const target=y+diff*BigInt(t)/LL,at=min(target-8n);
       if(at>=arr.length||arr[at]>target+8n){hist[t]++;pass=false;break;}}
     if(pass){good++;if(wits.length<8)wits.push({y:String(y),diff:String(diff),rows:Array.from({length:k},(_,u)=>{const target=y+diff*BigInt(u)/LL;let i=min(target-8n),ls=[];for(;i<arr.length&&arr[i]<=target+8n;i++)ls.push(...labels.get(arr[i]));return ls})});}
   }
 }
 return {k,Q,phase,minimum_exponent:low,maximum_relative_exponent:cap,precision_bits:String(precision),centers:arr.length,endpoint_candidates:candidates,failed_first_at_index:hist,accepted_approximate:good,examples:wits};
}
function finiteAP(k,D) {
  const f=[0n,1n],max=BigInt((k-1)*D);while(f.at(-1)<=max)f.push(f.at(-1)+f.at(-2));const K=Math.max(6,f.length+2);while(f.length<=2*K)f.push(f.at(-1)+f.at(-2));
  const S=new Set, lab=new Map;for(let i=2;i<=2*K;i++)for(let j=2;j<=K;j++)if(i%3||j%3){const x=f[i]+f[j]**2n;S.add(x);if(!lab.has(x))lab.set(x,[i,j])}
  const a=[...S].sort((a,b)=>a<b?-1:1),ans=[],bound=BigInt(D);let possible=0;
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){const d=a[j]-a[i];if(d>bound)break;possible++;
   let t=2;for(;t<k;t++)if(!S.has(a[i]+BigInt(t)*d))break;
   if(t===k)ans.push({base:String(a[i]),step:String(d),rows:Array.from({length:k},(_,h)=>lab.get(a[i]+BigInt(h)*d))});
  }
  return {length:k,max_step:D,K,rectangle:[2*K,K],distinct_shifts:a.length,candidate_pairs:possible,progressions:ans};
}
function fullSix(){
 const Q=100000,k=6,phases=Array.from({length:6},(_,i)=>restrictedProgressions(k,Q,i));
 const expected={0:[[[-1,2],[1,-2]],[[3,-2]],[[4,-2]],[[1,6]],[[5,2]],[[4,6]]],
  4:[[[1,-2]],[[3,-2]],[[4,-2]],[[1,6]],[[3,6]],[[4,6]]],
  5:[[[-1,-1]],[[1,3]],[[3,3]],[[4,3]],[[5,-1]],[[0,7]]]};
 if(BigInt(Q)*(6n*5n**35n*8n**4n+4n*5n**39n)>=8n**39n)throw Error("rounding");
 function field(e){let a=1n,b=0n;if(e>=0)for(let j=0;j<e;j++)[a,b]=[b,a+b];else for(let j=0;j>e;j--)[a,b]=[b-a,a];return [a,b]}
 function term(a,b){const [x,y]=field(a),[u,v]=field(b);return[2n*y-x+u,2n*x+y+v]}
 const gap=term(2,0);gap[0]-=1n;
 for(const ph of phases){
   const list=expected[ph.phase];if(ph.accepted_approximate!==(list?1:0))throw Error("phase count");
   if(!list)continue;
   if(JSON.stringify(ph.examples[0].rows)!==JSON.stringify(list))throw Error("label completeness");
   for(let h=0;h<6;h++)for(const [a,b] of list[h]){
     if((b+ph.phase)%2!==0||((a+ph.phase)%3===0&&(b+ph.phase)%6===0))throw Error("eligibility");
     if((b-list[0][0][1])%4!==0)throw Error("square-index parity");
     const z=term(a,b),c=ph.phase===5?2n:4n;
     if(z[0]!==c+BigInt(h)*gap[0]||z[1]!==BigInt(h)*gap[1])throw Error("exact field AP");
   }
 }
 const finite=finiteAP(6,30000000),target=[[2,1],[2,5],[6,8]];
 const F=[0,1];while(F.at(-1)<=60000000)F.push(F.at(-1)+F.at(-2));
 for(let n=5;F[n+2]<=30000000;n++){
   if(![0,4,5].includes(n%6))continue;
   const start=n%2?F[n-1]+F[(n-1)/2]**2:F[n+1]+F[(n-2)/2]**2;
   target.push([start,F[n+2]]);
 }
 const observed=finite.progressions.map(v=>[Number(v.base),Number(v.step)]),sort=(a,b)=>a[1]-b[1];
 if(JSON.stringify(target.sort(sort))!==JSON.stringify(observed.sort(sort)))throw Error("finite bridges");
 return{lower_candidates:observed,finite,phases,relation:"z_h=c+h sqrt(5) phi^2; all original squared indices have one sign parity within each template",exit:0};
}
if(require.main===module)console.log(JSON.stringify(fullSix(),null,2));
module.exports={fullSix,restrictedProgressions,finiteAP};
