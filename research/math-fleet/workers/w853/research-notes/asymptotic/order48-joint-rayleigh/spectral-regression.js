function symScale(f,n){let h=Array(n).fill(1.65),err=0;for(let l=0;l<500;l++){let mass=h.map((x,i)=>x*h.reduce((s,y,j)=>s+y*f[Math.abs(i-j)],0)/(n*n));err=Math.max(...mass.map(v=>Math.abs(v-1)));if(err<1e-14)break;h=h.map((x,i)=>x/Math.sqrt(mass[i]));}return {h,err};}
function natural(n){const f=Array.from({length:n},(_,i)=>i),{h}=symScale(f,n),S=h.map((v,i)=>h.map((w,j)=>v*w*f[Math.abs(i-j)]/(n*n)));
 function eig(even){let u=Array.from({length:n},(_,i)=>Math.cos((even?2:1)*Math.PI*(i+.5)/n));for(let l=0;l<120;l++){let v=S.map(r=>-r.reduce((s,x,j)=>s+x*u[j],0)),m=v.reduce((s,x)=>s+x)/n;v=v.map((x,i)=>(x+(even?1:-1)*v[n-1-i])/2-(even?m:0));const a=Math.hypot(...v);u=v.map(x=>x/a);}return u.map((_,i)=>Math.round(5e11*(u[i]+(even?1:-1)*u[n-1-i])));}
 return {n,scale:h.map((_,i)=>Math.round(5e11*(h[i]+h[n-1-i]))),u:eig(false),w:eig(true)};
}
function engine(){function visit(order,L,cb){const n=order-1;let r=0;while((r+1)*(r+2)<=L)r++;if(2*r+1>30)throw Error('width');const B=L+1;let keys=[((1<<r)-1)*B],steps=0;
 for(let i=1;i<=n;i++){const id=new Map(),floors=new Map(),next=[],edges=[];for(let j0=0;j0<keys.length;j0++){let en=keys[j0]%B,mask=(keys[j0]-en)/B;
 for(let j=Math.max(1,i-r);j<=Math.min(n,i+r);j++){const pos=1<<(j-i+r);if(mask&pos)continue;const used=mask|pos;if(!(used&1))continue;const m=used>>>1,e=en+(j-i)**2;if(e>L)continue;
 if(!floors.has(m)){let a=i+1,fl=0;for(let q=Math.max(1,i+1-r);q<=Math.min(n,i+r);q++)if(!(m&(1<<(q-i-1+r)))){fl+=(q-a)**2;a++;}floors.set(m,fl);}
 if(e+floors.get(m)>L||i===n&&e!==L)continue;const k=m*B+e;let ix=id.get(k);if(ix===undefined){ix=next.length;id.set(k,ix);next.push(k);}edges.push(j0,ix,j);}}
 cb(i,keys,next,edges);steps+=edges.length/3;keys=next;}return keys.length;}
 function maximize(n,L,fs){const count=fs.length,edges=Array.from({length:n},(_,d)=>Array.from({length:n},(_,j)=>(!d||!j||(j-d)**2+Math.abs(j-d)>L)?null:fs.map(f=>Number(f(d,j)))));if(edges.flat().some(a=>a&&a.some(t=>!Number.isSafeInteger(t)||Math.abs(t)>Number.MAX_SAFE_INTEGER/(n-1))))throw Error('unsafe');
 let val=new Float64Array(count);const num=visit(n,L,(d,_,next,ev)=>{const nv=new Float64Array(next.length*count);nv.fill(-Infinity);for(let k=0;k<ev.length;k+=3){const a=ev[k]*count,b=ev[k+1]*count,w=edges[d][ev[k+2]];for(let z=0;z<count;z++)nv[b+z]=Math.max(nv[b+z],val[a+z]+w[z]);}val=nv;});if(num!==1)throw Error('empty');return {best:Array.from(val,BigInt)};}
 return {maximize};
}
function evaluate(p,even,n,op,blo,bhi,Y,vmin,vmax,G){
 const c=k=>p[k]/1e12,l=even?.228:.5,ry=Math.sqrt(Y),err=c('xResidual')*ry+c('xMax')*Y*(1+op)+ry*(c('xMax')*c('Eone')+c('Ex')),center=even?((c('sumU')+Math.sqrt(c('normHi'))*ry/vmin)**2/n):0;
 let headL=c('headLo'),headH=c('headHi');for(const [sign,t,s,M] of p.rays){let cap=M/1e12-t/1e4*(t<0?bhi:blo)-s/1e4*G;if(sign===1)headL=Math.max(headL,c('baseLo')-cap);else headH=Math.min(headH,c('baseHi')+cap);}
 const err0=2*l*err,rem=l*c('uMax')**2*Y*(1+2*vmin)/vmin**2,dl=c('normLo')/vmax**2-center,dh=c('normHi')/vmin**2,lo=headL-err0-rem,hi=headH+err0+(1+l)*center;
 const lower=l+Math.min(lo/dl,lo/dh),upper=l+Math.max(hi/dl,hi/dh),r=vmax*(c('uResidual')+c('Eu'))+l*(1+1/vmin)*c('uMax')*ry,rest=vmax*vmax*(op+(even?.05:.1));
 return [lower,lower>rest?upper+r*r/dl/(lower-rest):Infinity,upper,err,headL,headH];
}
function check(s,M,z){
 const N=s.n,c=s.scale.map(x=>x/1e12),P=['even','odd'],g=engine();const cases=[];
 for(const L of [2,8,18,32,50,72]){const rr=Math.sqrt(L/2),p=P.map(mode=>M.price(s,L,g,M.adjoint(s,mode),mode));let margin=1;
 for(let start=1;start<N-rr;start+=3){const f=Array.from({length:N},(_,i)=>i);[f[start],f[start+rr]]=[f[start+rr],f[start]];const h=symScale(f,N).h,v=h.map((a,i)=>a/c[i]),Y=v.reduce((a,b)=>a+(b-1)**2,0),A=c.map((a,i)=>c.map((b,j)=>a*b*(f[Math.abs(i-j)]-Math.abs(i-j))/(N*N))),raw=A.flat().reduce((a,b)=>a+b,0)*N*N/L,F=A.flat().reduce((a,b)=>a+b*b,0),vv=N*N*F/L,B=h.map((a,i)=>h.map((b,j)=>1/N-a*b*f[Math.abs(i-j)]/(N*N))),vmin=Math.min(...v),vmax=Math.max(...v);
  for(let k=0;k<2;k++){const even=k===0;let a=s[even?'w':'u'].map(q=>q/1e12),lambda=0;for(let j=0;j<45;j++){let w=B.map(r=>r.reduce((t,h,i)=>t+h*a[i],0)),m=w.reduce((t,v)=>t+v)/N;w=w.map((x,i)=>(x+(even?1:-1)*w[N-i-1])/2-(even?m:0));lambda=Math.hypot(...w);a=w.map(v=>v/lambda);}
   let [low,high]=evaluate(p[k],even,N,Math.sqrt(F),vv,vv,Y,vmin,vmax,raw);if(low>lambda+1e-9||high<lambda-1e-9)throw Error('rayleigh fixture '+JSON.stringify({L,start,even,low,lambda,high}));
   margin=Math.min(margin,lambda-low,high-lambda);cases.push({L,start,even,lambda,low,high});}
 }if(typeof notify==="function")notify([L,margin]);}
return {tests:cases.length,minMargin:Math.min(...cases.map(x=>Math.min(x.lambda-x.low,x.high-x.lambda))),sample:cases.find(v=>v.L===50&&v.even&&v.start===7)};}
module.exports={natural,engine,check};
