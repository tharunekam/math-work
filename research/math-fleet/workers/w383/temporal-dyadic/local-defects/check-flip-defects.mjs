function potency(state){
 const u=state&1,b=(state>>1)&1,e=(state>>2)&1;
 const west=u+2*Number(!u&&!b&&e);
 return [2*west+b,2*(1-u)+b,west];
}
function localFlux(){
 let min=[Infinity,Infinity,Infinity],count=0;
 for(let s=0;s<8;s++)for(let left=0;left<2;left++)for(let right=0;right<2;right++){
  const t=(((s<<1)|left)^(s|((s>>1)|(right<<2))))&7;
  const b=(s>>1)&1,E=left^b,T=((s^t)>>1)&1,U=(s^t)&1;
  const p=potency(s),q=potency(t),slack=[3*T+q[0]-2*E-p[0],2*E+q[1]-T-p[1],2*T+q[2]-U-p[2]];
  min=min.map((x,i)=>Math.min(x,slack[i]));count++;
 }
 if(min.some(x=>x<0))throw Error("false local inequality");
 return {transitions:count,minimumSlacks:min};
}
function ringFlux(){
 const R=[1,67,100,63],out=[];
 for(let i=0;i<3;i++){
  let E=0,T=0,U=0;const j=(i+6)%7,k=(i+5)%7;
  for(let t=0;t<4;t++){
   const row=R[t],next=R[(t+1)%4];
   const l=(row<<1)|(row>>6),r=(row>>1)|((row&1)<<6);
   if(((l^(row|r))&127)!==next)throw Error("cyclic source mismatch");
   E+=((row>>i)^(row>>k))&1; T+=((row^next)>>i)&1; U+=((row^next)>>j)&1;
  }out.push({site:i,E,T,U});
 }
 if(2*out[0].E!==3*out[0].T||out[1].T!==2*out[1].E||out[2].U!==2*out[2].T)throw Error("non-sharp");
 return out;
}
function singletonFlux(N,notify=()=>{}){
 let row=1n,E=0,T=0,U=0,black=0;const snapshots=[];
 for(let t=0;t<N;t++){
  const mid=t<2?Number(row<<BigInt(2-t)):Number((row>>BigInt(t-2))&15n);
  const next=(row<<2n)^((row<<1n)|row);
  const n=Number((next>>BigInt(t))&7n);
  const u=(mid>>1)&1,b=(mid>>2)&1,b1=(n>>1)&1,u1=n&1;
  E+=b^(mid&1);T+=b^b1;U+=u^u1;black+=b;row=next;
  if(2*E>3*T+4||T>2*E+3||U>2*T+2)throw Error("singleton prefix violation");
  if(((t+1)&t)===0||t+1===N)snapshots.push({N:t+1,E,T,U,black});
  if((t+1)%131072===0)notify(t+1);
 }
 return {N,E,T,U,black,snapshots};
}

const N=Number(process.argv[2]||524288);
console.log(JSON.stringify({local:localFlux(),optimalRing:ringFlux(),singleton:singletonFlux(N)},null,2));
