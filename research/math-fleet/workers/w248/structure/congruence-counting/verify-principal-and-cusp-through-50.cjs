'use strict';
function primitiveRows(radius){
 const H=11000,W=2*H+1,encode=(a,b)=>(a<0||!a&&b<0)?(H-a)*W+H-b:(H+a)*W+H+b;
 let front=[encode(0,1)],seen=new Set(front);const endpoints=[1],rows=[[0,1]],maxima=[1];let ht=1;
 for(let d=1;d<=radius;d++){
  const next=[];for(const key of front){const a=Math.floor(key/W)-H,b=key%W-H;
   for(const code of [encode(b,-a),encode(a,b+a),encode(a,b-a)])if(!seen.has(code)){
    const r=Math.floor(code/W)-H,t=code%W-H;ht=Math.max(ht,Math.abs(r),Math.abs(t));if(ht>=H-1)throw Error('capacity');
    seen.add(code);next.push(code);rows.push([r,t]);
   }
  }front=next;endpoints.push(rows.length);maxima.push(ht);
 }
 return {rows,endpoints,maxima};
}
function groupHalf(radius){
 const A=[[1,0,0,1]],levels=[1],seen=new Set(['1,0,0,1']),byRow=new Map(),size=[];
 function rowIndex(z){const [a,b,c,d]=z,sgn=c<0||!c&&d<0?-1:1;return [sgn*c,sgn*d,sgn*a,sgn*b];}
 let begin=0;for(let r=0;r<=radius;r++){
  const end=A.length;size.push(end-begin);
  for(let i=begin;i<end;i++){
   const [a,b,c,d]=A[i],[k,l,e,f]=rowIndex(A[i]),key=k+','+l;
   let list=byRow.get(key);if(!list){list=[];byRow.set(key,list);}list.push([e,f,r]);
   if(r===radius)continue;
   for(let z of [[b,-a,d,-c],[a,b+a,c,d+c],[a,b-a,c,d-c]]){
    if(z[0]<0||!z[0]&&z[1]<0)z=z.map(t=>-t);
    const h=z.join();if(!seen.has(h)){seen.add(h);A.push(z);}
   }
  }
  begin=end;if(r<radius)levels.push(A.length);
 }
 return {byRow,levels,size};
}
function principalAndCuspCensus(length,minN,short){
 const r=Math.floor(length/2),t=length-r,{rows,endpoints,maxima}=primitiveRows(t),H=maxima[r]+maxima[t],a=rows.slice(0,endpoints[r]),b=rows;
 const gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x),seen=new Map(),powers=new Map(),fibers=new Map(),slope=Math.floor(H/minN),{byRow,levels}=groupHalf(t);let rowTests=0,matrixTests=0;
 function test(x,y,w,z,i,j,sign){
  const gap=Math.abs(i?(x-w)/i:(y-z)/j);if(gap<minN||!Number.isInteger(gap))return;
  const A=byRow.get(x+','+y),B=byRow.get(sign*w+','+sign*z);
  for(let f=1;f*minN<=gap;f++){if(gap%f)continue;const n=gap/f;rowTests++;
   for(const [a,b,l]of A)if(l<=r)for(const [c,d,h]of B){matrixTests++;
    if(l+h<=short){
     const residue=(sign*(b*c-a*d)%n+n)%n,abs=Math.min(residue,n-residue);
     if(abs>short){if(!powers.has(n))powers.set(n,new Map());const prev=powers.get(n);prev.set(abs,Math.min(prev.get(abs)??Infinity,l+h));}
    }
    if((a-sign*c)%n||(b-sign*d)%n)continue;
    const norm=v=>(v%n+n)%n,K1=[a,b,x,y].map(norm).join(','),K2=[-a,-b,-x,-y].map(norm).join(','),key=K1<K2?K1:K2;
    if(!fibers.has(n))fibers.set(n,new Map());const classes=fibers.get(n);
    if(!classes.has(key))classes.set(key,new Map());const E=classes.get(key);
    E.set([a,b,x,y].join(','),[l,x,y]);E.set([c,d,sign*w,sign*z].join(','),[h,sign*w,sign*z]);
    const old=seen.get(n);if(!old||l+h<old.length)seen.set(n,{length:l+h,A:[a,b,x,y],B:[c,d,sign*w,sign*z]});
   }
  }
 }
 for(let i=0;i<=slope;i++)for(let j=-slope;j<=slope;j++){if(!i&&j<1||gcd(i,j)!==1)continue;
  const buckets=new Map();for(const v of a){const [x,y]=v,key=i*y-j*x;let q=buckets.get(key);if(!q){q=[];buckets.set(key,q);}q.push(v);}
  for(const [w,z]of b)for(const sign of [-1,1]){const q=buckets.get(sign*(i*z-j*w));if(!q)continue;
   for(const [x,y] of q)test(x,y,sign*w,sign*z,i,j,sign);
  }
 }
 return {length,minN,H,projectiveBall:levels[t],rowTests,matrixTests,hits:[...seen].sort((u,v)=>u[0]-v[0]),collisions:[...fibers].sort((a,b)=>a[0]-b[0]).map(([n,classes])=>{const sizes={},pure=[],depths=new Set();let loss=0;for(const C of classes.values()){sizes[C.size]=(sizes[C.size]||0)+1;loss+=C.size-1;for(const [mat,[l,x,y]] of C){depths.add(l);if(!x)pure.push(mat);}}return {n,loss,sizes,pure,depths:[...depths].sort((a,b)=>a-b)};}),powers:[...powers].sort((u,v)=>u[0]-v[0]).map(([n,hs])=>[n,[...hs].sort((u,v)=>u[0]-v[0])])};
}
function shortPowerLift(n,k,limit){
 const mod=(a,m)=>(a%m+m)%m;
 function inv(a,m){let x=mod(a,m),y=m,s=1,t=0;while(y){const q=Math.floor(x/y);[x,y]=[y,x-q*y];[s,t]=[t,s-q*t];}return x===1?mod(s,m):null;}
 function word([a,b,c,d]){const qs=[];let cost=0;
  while(c){let q=Math.round(a/c);cost+=Math.abs(q)+1;if(cost>=limit)return null;qs.push(q);[a,b,c,d]=[-c,-d,a-q*c,b-q*d];}
  if(Math.abs(a)!==1||a!==d)throw Error('determinant');cost+=Math.abs(b);return cost<limit?{length:cost,quotients:qs,tail:a*b}:null;
 }
 for(let z=1;z<=230;z++)for(let x=-z;x<=z;x++){
    const a=1+n*x,c=n*z,h=inv(a,c);if(h===null)continue;
    let y=mod((z*k-x)*h,c);if(2*y>c)y-=c;
    const d=1+n*y,b=(x+y+n*x*y)/z;
    if(!Number.isSafeInteger(b)||mod(b,n)!==k)throw Error('lift residue');
    const A=[a,b,c,d],w=word(A);if(w)return {A,...w};
 }
 return null;
}
function smallK(n,k){
 // Projective integral ball sizes at radii ≥2 are 2 F_(r+4)−6.
 // Twice the projective ball at k+2 contains the entire signed ball there.
 let a=0,b=1;for(let i=0;i<k+6;i++)[a,b]=[b,a+b];
 let group=n*n*n,t=n;for(let p=2;p*p<=t;p++)if(t%p===0){group=group/(p*p)*(p*p-1);while(t%p===0)t/=p;}if(t>1)group=group/(t*t)*(t*t-1);
 return {group,upper:4*a,diameterTooLarge:4*a<group};
}

function checkWord(n,k,w){
 let a=1,b=0,c=0,d=1;
 const mod=x=>(x%n+n)%n;
 for(const q of w.quotients){b=mod(b+a*q);d=mod(d+c*q);[a,b,c,d]=[mod(-b),a,mod(-d),c];}
 b=mod(b+a*w.tail);d=mod(d+c*w.tail);
 const sign=a===1?1:a===n-1?-1:0;
 if(!sign||c||b!==mod(sign*k)||d!==mod(sign)||w.length!==w.quotients.reduce((s,q)=>s+Math.abs(q)+1,Math.abs(w.tail))||w.length>=k)throw Error('invalid translation witness');
}
function verify(){
 const census=principalAndCuspCensus(50,1341,45),certificates=[];
 if(census.projectiveBall!==1028452||census.hits.length!==43||census.hits.some(([,h])=>h.length!==50))throw Error('principal systole');
 if(census.powers.length!==44)throw Error('short translations');
 for(const [n,rs] of census.powers){
  const out=[];
  for(let k=25;200*k<=93*n;k++){
   if(!rs.some(([v])=>[-1,0,1].some(e=>{const w=(2*k+e)%n;return Math.min(w,n-w)===v;})))continue;
   const test=smallK(n,k);
   if(test.diameterTooLarge){out.push({k,small:true,upper:test.upper,group:test.group});continue;}
   const w=shortPowerLift(n,k,k);if(!w)throw Error('remaining split candidate');checkWord(n,k,w);out.push({k,word:w});
  }
  certificates.push([n,out]);
 }
 if(certificates.reduce((s,[,list])=>s+list.length,0)!==184)throw Error('candidate count');
 return {census,certificates};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify,primitiveRows,groupHalf,principalAndCuspCensus,shortPowerLift,checkWord,smallK};
