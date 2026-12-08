function restrictedProgressions(k,Q=10000,phase=0) {
 const low=-38,cap=20+32*k+16,precision=BigInt(Math.max(256,Math.ceil(cap*0.8)+100)),M=1n<<precision,den=2n*M,S=BigInt(Q);
 function sqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
 const z=sqrt(5n*M*M),F=M+z;if(z*z>5n*M*M||(z+1n)**2n<=5n*M*M)throw Error("bad sqrt");
 const p=[[1n,0n]];
 for(let i=0;i<-low;i++){const [a,b]=p[0];p.unshift([b-a,a])}
 for(let i=0;i<cap;i++){const [a,b]=p.at(-1);p.push([b,a+b])}
 const pool=[[0n,0n],...p],set=new Set;
 for(let i=0;i<pool.length;i++)for(let j=0;j<pool.length;j++){const s=i-1+low+phase,twoT=j-1+low+phase;if(j>0&&twoT%2!==0)continue;if(i>0&&j>0&&s%3===0&&twoT%6===0)continue;const [a,b]=pool[i],[c,d]=pool[j];const u=2n*b-a+c,v=2n*a+b+d;
   if((v<0n?-v:v)*S>=den)throw Error("field underresolution");
   const num=S*(den*u+F*v);set.add(num>=0n?num/den:-((-num+den-1n)/den))}
 const arr=[...set].sort((a,b)=>a<b?-1:1),L=k-1,LL=BigInt(L);
 const rangeLo=5n*S*LL-8n,rangeHi=(81n*S*LL)/10n+8n;
 const min=(a)=>{let p=0,q=arr.length;while(p<q){const i=(p+q)>>>1;if(arr[i]<a)p=i+1;else q=i}return p};
 let candidates=0;const hist=Array(k).fill(0),wits=[];let good=0;
 for(const y of arr){
   const l=min(y+rangeLo),u=min(y+rangeHi+1n);
   for(let j=l;j<u;j++){const diff=arr[j]-y;candidates++;let pass=true;
     for(let t=1;t<L;t++){const target=y+diff*BigInt(t)/LL,at=min(target-8n);
       if(at>=arr.length||arr[at]>target+8n){hist[t]++;pass=false;break;}}
     if(pass){good++;if(wits.length<8)wits.push([String(y),String(diff)]);}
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
function certifySeven(){
 const k=7,Q=10000,small=finiteAP(k,30000000),phases=Array.from({length:6},(_,p)=>restrictedProgressions(k,Q,p));
 if(small.progressions.length||phases.some(x=>x.accepted_approximate!==0))throw Error("possible seven-term progression");
 if(267914296<=180000000||2*9227465+5702887>=30000000)throw Error("thresholds");
 if(8n**16n<=162n*5n**16n||8n**36n<=1278n*5n**36n)throw Error("upper clusters");
 if(10000n*(6n*5n**35n*8n**4n+4n*5n**39n)>=8n**39n)throw Error("discarded low terms");
 const lower=[[2,2],[3,2],[4,2],[2,3],[5,2],[4,3]],F=[0,1,1,2,3,5];
 lower.forEach(([s,t],j)=>{if(s<2||t<2||!(F[s]%2||F[t]%2)||F[s]+F[t]**2!==j+2)throw Error("six-term lower bound")});
 return {maximum_length:6,lower_witnesses:lower,small,large:phases,completed_phase_count:phases.length,exit:0};
}
if(require.main===module)console.log(JSON.stringify(certifySeven(),null,2));
module.exports={certifySeven,restrictedProgressions,finiteAP};
