import {selmer,parity,modPow,squareRoot} from '../five-mark-1-2-53/split-descent.mjs';

function cassels(cfg,rec) {
 function verify(c,why){if(!c)throw Error('Cassels: '+why);}
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),mod=(a,p)=>(a%p+p)%p;
 function ord(n,p){verify(n!==0n,'zero tangent');let v=0;while(n%p===0n){v++;n/=p;}return[v,n];}
 function hilbert(a,b,p){const [s,A]=ord(a,p),[t,B]=ord(b,p);
  if(p===2n){const k=x=>Number(mod(x,8n)),n=x=>[3,7].includes(k(x))?1:0,f=x=>[3,5].includes(k(x))?1:0;return(n(A)*n(B)+s*f(B)+t*f(A))%2;}
  const residue=x=>modPow(x,(p-1n)/2n,p)===1n?0:1;
  return((p%4n===3n?s*t:0)+s*residue(B)+t*residue(A))%2;
 }
 const [a,b,c]=cfg.abc.map(BigInt),e=[-a*b,-a*c,-b*c],d=rec.classes[0].map(BigInt),dd=rec.classes[1].map(BigInt);
 const lines=rec.lines.map(x=>x.map(BigInt));
 const s=selmer(cfg),label=[-1n,...cfg.primes.map(BigInt)];
 function signedMask(t){let v=abs(t),m=t<0n?1:0;for(let i=1;i<label.length;i++)while(v%label[i]===0n){v/=label[i];m^=1<<i;}
  verify(squareRoot(v)**2n===v,'rational squareclass');return m;}
 for(const group of [d,dd]){const klass=signedMask(group[2])|(signedMask(group[1])<<label.length);
   verify((signedMask(group[0])^signedMask(group[1])^signedMask(group[2]))===0,'square norm');
   verify(s.independent.every(row=>parity(row&klass)===0),'class in Selmer subgroup');}
 for(let i=0;i<3;i++){const j=(i+1)%3,k=(i+2)%3,[T,V,W]=rec.conic_points[i].map(BigInt);
  verify((e[j]-e[k])*T*T+d[j]*V*V-d[k]*W*W===0n,'conic');
  const v=[(e[j]-e[k])*T,0n,0n,0n];v[j+1]=d[j]*V;v[k+1]=-d[k]*W;
  const g=v.reduce(gcd,0n);verify(g>0n&&v.every((z,t)=>z/g===lines[i][t]),'tangent');
 }
 verify(dd.every(v=>v>0n),'real Hilbert symbol');
 verify(rec.local.map(row=>Number(row.p)).join()===cfg.primes.join(),'bad places');
 let sum=0;
 for(const row of rec.local){const p=BigInt(row.p),m=p**BigInt(row.precision),P=row.local_point.map(BigInt);
  const x=BigInt(row.n),q=BigInt(row.q),S=BigInt(row.scale),c=p===2n?1:0;
  verify(P[0]===q*S,'homogeneous scale');const values=lines.map(line=>mod(line.reduce((v,z,i)=>v+z*P[i],0n),m));
  verify(values.every((v,i)=>v!==0n&&v===BigInt(row.tangents[i])),'tangent lift');
  const h=Math.max(...values.map(v=>ord(v,p)[0]+(p===2n?3:1)));
  for(let i=0;i<3;i++){const num=(x-e[i]*q*q)*S*S;
   verify(num%d[i]===0n,'radicand integral');const rad=num/d[i],[z,U]=ord(rad,p);
   verify(z%2===0&&(p===2n?mod(U,8n)===1n:modPow(U,(p-1n)/2n,p)===1n),'local ordinate exists');
   const u=P[i+1];if(u%p**BigInt(h)===0n){verify(z>=2*h,'zero lift');continue;}
   const v=ord(u,p)[0],err=u*u-rad;
   if(err)verify(ord(err,p)[0]>=Math.max(2*(v+c)+1,h+v+c),'Hensel lift');
  }
  const bits=values.map((v,i)=>hilbert(v,dd[i],p));
  verify(bits.every((v,i)=>v===Number(row.bits[i])),'Hilbert bits');sum+=bits.reduce((a,b)=>a+b,0);
 }
 verify(sum%2===1&&Number(rec.global_bit)===1,'nonzero alternating pairing');return {selmerDimension:s.rankBound+2,places:rec.local.length,globalBit:sum%2};
}
export {cassels};
