function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}

function quarterPell() {
 const bases=[];
 for(let y=1;y<=91;y++)for(let x=-521;x<=521;x++)if((x-59)%132===0&&x*x-33*y*y===-512)bases.push([x,y]);
 if(JSON.stringify(bases)!=='[[59,11]]')throw Error('first norm orbit');
 const dual=[];for(let b=1;b<=3;b++)for(let a=-3;a<=3;a++)if(a*a-3*b*b===-11)dual.push([a,b]);
 if(JSON.stringify(dual)!=='[[-1,2],[1,2]]')throw Error('second norm orbit');
 const S=1n<<500n,C=(n)=>[n*S,n*S],add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sc=(x,k)=>[x[0]*k,x[1]*k],ceil=(a,b)=>(a+b-1n)/b,mul=(x,y)=>[x[0]*y[0]/S,ceil(x[1]*y[1],S)],div=(x,y)=>[x[0]*S/y[1],ceil(x[1]*S,y[0])];
 const root=(n)=>{let x=isqrt(n*S*S);return[x,x+1n];};
 function series(x){const z=div([x[0]-S,x[1]-S],add(x,C(1n))),z2=mul(z,z);if(z[0]<0n||z[1]*2n>S)throw Error('log reduction');let y=z,sum=[0n,0n];for(let j=0;j<300;j++){const d=BigInt(2*j+1);sum=add(sum,[y[0]/d,ceil(y[1],d)]);y=mul(y,z2);}return[2n*sum[0],2n*sum[1]+2n];}
 const ln2=series(C(2n));function log(x){let j=0n;while(x[0]>=2n*S){x=[x[0]/2n,ceil(x[1],2n)];j++;}return add(series(x),sc(ln2,j));}
 const A=add(C(59n),sc(root(33n),11n)),U=add(C(1057n),sc(root(33n),184n)),V=add(C(2n),root(3n)),C0=div(sc(root(3n),11n),C(2n));
 const lt=div(log(U),log(V)),M=10n**23n,out=[];
 const near=(n)=>{n=(n%S+S)%S;return n<S-n?n:S-n;};
 for(const sign of [-1n,1n]){
  const b=add(C(sign),sc(root(3n),2n)),mu=div(log(div(A,mul(C0,b))),log(V));
  let n=lt[0],d=S,q0=1n,q1=0n,chosen=null;
  while(d) {
   const a=n/d,q=a*q1+q0;[n,d]=[d,n-a*d];[q0,q1]=[q1,q];
   if(q<10n*M)continue;
   const thetaUpper=near(q*lt[0])+q*(lt[1]-lt[0]),muLower=near(q*mu[0])-q*(mu[1]-mu[0]);
   if(10n*(muLower-M*thetaUpper)<=S)continue;
   let k=0,bound=1n;while(bound<=20n*q){bound*=2000n;k++;}
   chosen={sign:Number(sign),q:String(q),kStrict:k};break;
  }
  if(!chosen)throw Error('no reduction denominator');out.push(chosen);
 }
 const results=[];let R=59n,Y=11n;
 for(let k=0;k<Math.max(...out.map(x=>x.kStrict));k++){
  if((R-59n)%132n)throw Error('Pell index');const m=(R-59n)/132n,G=12n*m*m+9n*m+1n,w=isqrt(G);
  if(w*w===G)results.push({k,m:String(m),w:String(w)});
  [R,Y]=[1057n*R+6072n*Y,184n*R+1057n*Y];
 }
 if(JSON.stringify(results)!=='[{"k":0,"m":"0","w":"1"}]')throw Error('final index');
 return {reductions:out,results};
}

function integerAffinePell() {
 const bases=[];for(let y=1;y<=23;y++)for(let x=-131;x<=131;x++)if((x-23)%33===0&&x*x-33*y*y===-32)bases.push([x,y]);
 if(JSON.stringify(bases)!=='[[-10,2],[-109,19]]')throw Error('integral Pell representatives');
 const S=1n<<500n,C=(n)=>[n*S,n*S],add=(x,y)=>[x[0]+y[0],x[1]+y[1]],sc=(x,k)=>[x[0]*k,x[1]*k],ceil=(a,b)=>(a+b-1n)/b,mul=(x,y)=>[x[0]*y[0]/S,ceil(x[1]*y[1],S)],div=(x,y)=>[x[0]*S/y[1],ceil(x[1]*S,y[0])];
 const root=(n)=>{let x=isqrt(n*S*S);return[x,x+1n];};
 function series(x){const z=div([x[0]-S,x[1]-S],add(x,C(1n))),z2=mul(z,z);if(z[0]<0n||z[1]*2n>S)throw Error('log reduction');let y=z,sum=[0n,0n];for(let j=0;j<300;j++){const d=BigInt(2*j+1);sum=add(sum,[y[0]/d,ceil(y[1],d)]);y=mul(y,z2);}return[2n*sum[0],2n*sum[1]+2n];}
 const ln2=series(C(2n));function log(x){let j=0n;while(x[0]>=2n*S){x=[x[0]/2n,ceil(x[1],2n)];j++;}return add(series(x),sc(ln2,j));}
 const U=add(C(1057n),sc(root(33n),184n)),V=add(C(2n),root(3n)),C0=div(sc(root(3n),11n),C(8n));
 const lt=div(log(U),log(V)),M=10n**23n,out=[];
 const near=(n)=>{n=(n%S+S)%S;return n<S-n?n:S-n;};
 for(const [r0,y0] of bases)for(const sign of [-1n,1n]){
  const A=add(C(BigInt(r0)),sc(root(33n),BigInt(y0)));
  const b=add(C(sign),sc(root(3n),2n)),neg=div(log(div(mul(C0,b),A)),log(V)),mu=[-neg[1],-neg[0]];
  let n=lt[0],d=S,q0=1n,q1=0n,chosen=null;
  while(d) {
   const a=n/d,q=a*q1+q0;[n,d]=[d,n-a*d];[q0,q1]=[q1,q];
   if(q<10n*M)continue;
   const thetaUpper=near(q*lt[0])+q*(lt[1]-lt[0]),muLower=near(q*mu[0])-q*(mu[1]-mu[0]);
   if(10n*(muLower-M*thetaUpper)<=S)continue;
   let k=0,bound=1n;while(bound<=2000n*q){bound*=2000n;k++;}
   chosen={r:r0,sign:Number(sign),q:String(q),kStrict:k};break;
  }
  if(!chosen)throw Error('no reduction denominator');out.push(chosen);
 }
 const results=[];
 for(const [r0,y0] of bases){let R=BigInt(r0),Y=BigInt(y0);for(let k=0;k<Math.max(...out.filter(x=>x.r===r0).map(x=>x.kStrict));k++){
 if((R-23n)%33n)throw Error('Pell congruence');const t=(R-23n)/33n;if(t>0n){const G=12n*t*t+15n*t+4n,w=isqrt(G);if(w*w===G)results.push({k,t:String(t),w:String(w)});}
 [R,Y]=[1057n*R+6072n*Y,184n*R+1057n*Y];}}
 if(JSON.stringify(results)!=='[{"k":1,"t":"4","w":"16"}]')throw Error('integral Pell answer '+JSON.stringify(results));
 return {reductions:out,results};
}

function integralQuarterControl(){
 const mods=[9,16,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79],squares=mods.map(p=>new Set(Array.from({length:p},(_,j)=>j*j%p))),out=[];
 for(const [r,y]of [[-10,2],[-109,19]]){
  let R=BigInt(r),S=BigInt(y),states=mods.map(p=>[BigInt(p),R,S]),passed=0,answers=[];
  for(let k=0;k<=12500;k++){
   if(k>0&&states.every(([p,n],i)=>squares[i].has(Number((11n*(n+21n)%p+p)%p)))){
    passed++;const v=(R+21n)/11n,w=isqrt(v);if(w*w===v)answers.push([k,String((R-23n)/33n)]);
   }
   for(const st of states){const[p,n,u]=st;st[1]=(1057n*n+6072n*u)%p;st[2]=(184n*n+1057n*u)%p;}
   [R,S]=[1057n*R+6072n*S,184n*R+1057n*S];
  }
  out.push({seed:r,passed,answers});
 }
 if(out[0].passed!==3||out[1].passed!==5||out[0].answers.length||JSON.stringify(out[1].answers)!=='[[1,"4"]]')throw Error('bounded quarter control');
 return out;
}

export {quarterPell,integerAffinePell,integralQuarterControl};
