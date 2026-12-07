import {root} from '../../../../projective-grids/complete-three-fibers.mjs';
import {congruenceLines} from '../../../../projective-grids/balanced-pell-orbits.mjs';

function cycleLength(d,cap){
 const sb=root(d),s=Number(sb);
 if(4n*sb+16n>=1n<<53n)throw Error('unsafe reduced-state range');
 let p=s,q=1,prev=Number(d-sb*sb);
 for(let i=1;i<=cap;i++){const a=Math.floor((p+s)/q),n=a*q-p,next=prev+a*(p-n);prev=q;p=n;q=next;if(p===s&&q===1)return i;}
 return Infinity;
}

function principalMatrices(d,k,lines,primes,direct){
 const stride=1024,sb=root(d),s=Number(sb),M=primes.reduce((a,p)=>a*BigInt(p),1n),I=[1n,0n,0n,1n];
 if(4n*sb+16n>=1n<<53n)throw Error('unsafe reduced-state range');
 const mod=n=>(n%M+M)%M;
 const mul=(A,B)=>[mod(A[0]*B[0]+A[1]*B[2]),mod(A[0]*B[1]+A[1]*B[3]),mod(A[2]*B[0]+A[3]*B[2]),mod(A[2]*B[1]+A[3]*B[3])];
 const inverse=(A,e)=>[mod(e*A[3]),mod(-e*A[1]),mod(-e*A[2]),mod(e*A[0])];
 const append=(A,a)=>[mod(A[0]*a+A[1]),A[0],mod(A[2]*a+A[3]),A[2]];
 const points=new Map(),key=(p,q)=>p+','+q;
 let p=s,q=1,prev=Number(d-sb*sb),L=0,T=I,u=1,v=0,w=0,z=1;
 function fold(){T=mul(T,[BigInt(u),BigInt(v),BigInt(w),BigInt(z)]);u=z=1;v=w=0;}
 for(;;){
   if(L%stride===0){fold();points.set(key(p,q),[L,T]);}
   let a;
   if(direct){
     const old=BigInt(p),den=BigInt(q),at=(sb+old)/den,next=at*den-old,rem=d-next*next;
     if(rem%den!==0n)throw Error('inexact continued fraction');
     a=Number(at);p=Number(next);q=Number(rem/den);
   }else{
     a=Math.floor((p+s)/q);const next=a*q-p,nextQ=prev+a*(p-next);prev=q;p=next;q=nextQ;
   }
   if(u*a+v>1125899906842624)fold();
   [u,v,w,z]=[u*a+v,u,w*a+z,w];
   L++;if(p===s&&q===1)break;
 }
 fold();
 const early=[k],seeds=[];
 for(const [m,zz] of lines){
   const g=k/root(m);let p=-zz,q=m,n=0,E=I,wait=0;
   function row(F){return [mod(g*(m*F[0]+zz*F[2])),mod(g*(m*F[1]+zz*F[3]))];}
   for(;;){
     if(q>0n&&p<=sb&&p+q>sb&&p+sb>=q){
       const hit=points.get(key(Number(p),Number(q)));
       if(hit){
         const [i,C]=hit;let F=E,depth=n;
         if(i!==0){F=mul(E,mul(inverse(C,i%2===0?1n:-1n),T));depth+=L-i;}
         if(depth%2!==0&&L%2!==0){F=mul(F,T);depth+=L;}
         if(depth%2===0)seeds.push(row(F));
         break;
       }
       if(wait++>=stride)break;
     }
     const num=p+sb+(q<0n?1n:0n);let a=num/q;
     if(num%q!==0n&&(num<0n)!==(q<0n))a--;
     E=append(E,a);p=a*q-p;q=(d-p*p)/q;n++;
     if(q===(n%2===0?1n:-1n))early.push(row(E)[0]);
     if(n>stride+5000)throw Error('unexpected transient');
   }
 }
 return {L,advance:L%2?mul(T,T):T,seeds,early};
}

function ruleOut(data,heights,classes,ij,primes){
 const [a,b]=ij.map(i=>BigInt(heights[i])),gcd=(a,b)=>b?gcd(b,a%b):a;
 const residue=(x,p)=>Number((x%BigInt(p)+BigInt(p))%BigInt(p));
 let early=data.early.slice();const infos=[];
 for(const p of primes){
   const den=residue(2n*a*b,p),off=residue(a+b,p),hs=heights.map(x=>residue(BigInt(x),p)),ds=classes.map(x=>residue(BigInt(x),p));
   const allowedH=new Uint8Array(p);
   const squareSets=ds.map(d=>{const s=new Uint8Array(p);for(let y=0;y<p;y++)s[d*y*y%p]=1;return s;});
   for(let x=0;x<p;x++)if(hs.every((h,i)=>squareSets[i][(1+h*x)%p]))allowedH[(den*x+off)%p]=1;
   early=early.filter(H=>allowedH[residue(H,p)]);
   const [t,u,v,w]=data.advance.map(x=>residue(x,p)),rows=data.seeds.map(r=>r.map(x=>residue(x,p))),allowed=rows.map(()=>[]);
   let X=1,Y=0,Z=0,W=1,o=0;
   do{
     for(let j=0;j<rows.length;j++)allowed[j].push(allowedH[(rows[j][0]*X+rows[j][1]*Z)%p]);
     [X,Y,Z,W]=[(X*t+Y*v)%p,(X*u+Y*w)%p,(Z*t+W*v)%p,(Z*u+W*w)%p];
     if(++o>2*(p+1))throw Error('unexpected period of the advance in a finite field');
   }while(X!==1||Y!==0||Z!==0||W!==1);
   infos.push({p,o,allowed});
 }
 if(early.length)throw Error('an isolated norm event survives');
 let L=1n,rows=data.seeds.map(()=>[0n]),work=0;const used=[];
 while(rows.some(r=>r.length)){
   const choices=infos.map((q,i)=>({i,f:q.o/gcd(Number(L%BigInt(q.o)),q.o),p:q.p})).sort((a,b)=>a.f-b.f||a.p-b.p);
   if(!choices.length)throw Error('a norm orbit survives');
   const {i,f}=choices[0],{p,o,allowed}=infos.splice(i,1)[0];
   rows=rows.map((r,j)=>{const next=[];if(r.length*f>200000)throw Error('allocation cap');for(const n of r)for(let t=0;t<f;t++){work++;const z=n+BigInt(t)*L;if(allowed[j][Number(z%BigInt(o))])next.push(z);}return next;});
   L*=BigInt(f);used.push([p,o,rows.reduce((a,r)=>a+r.length,0)]);
 }
 return {indexModulus:String(L),work,used};
}

export function verifyCompressedField(t,fields,length,direct=false){
 const first=fields.findIndex(D=>cycleLength(BigInt(D),length)===length);
 if(first<0)throw Error('specified continued-fraction period not attained');
 const primes=[];
 for(let p=3;p<=251;p+=2){let prime=true;for(let j=3;j*j<=p;j+=2)if(p%j===0){prime=false;break;}if(prime)primes.push(p);}
 const ij=[[0,1],[0,2],[1,2]][first],d=BigInt(fields[first]),k=BigInt(t[ij[1]][0]-t[ij[0]][0]),lines=congruenceLines(d,k);
 const data=principalMatrices(d,k,lines,primes,direct);
 if(data.L!==length)throw Error('principal period mismatch');
 return {period:length,lines:lines.length,seeds:data.seeds.length,early:data.early.length,...ruleOut(data,t.map(r=>r[0]),t.map(r=>r[1]),ij,primes)};
}
