"use strict";
function testObstruction(k,limit=64) {
  if(k<1||k>8||limit>64||limit<=k)throw Error("supported orders 1..8 and horizon at most 64");
  const d=[1];for(let j=1;j<=k;j++)d.push(-d[j-1]*(k-j+1)/j);
  let bin=1n;for(let j=1;j<=k;j++)bin=bin*BigInt(limit+j)/BigInt(j);
  if(BigInt(k+1)*2n**BigInt(2*k)*bin>=2n**53n)throw Error("unsafe arithmetic");
  const v=new Float64Array(limit+1),p=Array(k+1).fill(0);
  v[0]=p[0]=1;
  let inspected=0,singular=0,checks=0,longest=k;
  let shiftAllowance=0,maximumShifted=0,shiftedWitness=null;
  let survivor=null;const levels=Array(limit+1).fill(0),U=[1],Y=[1];
  function tail(n) {
    if(survivor)return;
    longest=Math.max(longest,n-1);
    if(n-1+shiftAllowance>maximumShifted){maximumShifted=n-1+shiftAllowance;shiftedWitness={p:p.slice(),shift:shiftAllowance,U:U.slice(0,n),Y:Y.slice(0,n)};}
    if(n>limit){survivor={p:p.slice(),U:U.slice(0,n),Y:Y.slice(0,n)};return;}
    let v0=0,offset=0;
    for(let j=1;j<=k;j++) {v0-=d[j]*v[n-j];offset+=p[j]*v[n-j];}
    for(const u of [-1,1]) {
      checks++;
      const z=v0+u,y=z+offset;
      if(Math.abs(y)>1)continue;
      v[n]=z;U[n]=u;Y[n]=y;levels[n]++;
      tail(n+1);
    }
  }
  function prefix(n) {
    if(survivor)return;
    if(n>k) {
      inspected++;if(k===2) {
        if([p[0],p[0]+p[1],p[1]+p[2],p[2]].every(z=>Math.abs(z)<=1))return;
      } else if(p.reduce((a,b)=>a+b,0)===0)return;
      let degree=k;while(degree>0&&p[degree]===0)degree--;shiftAllowance=k-degree;
      singular++;tail(n);return;
    }
    let v0=0;
    for(let j=1;j<=n;j++)v0-=d[j]*v[n-j];
    for(const u of [-1,1]) {
      U[n]=u;v[n]=v0+u;
      let offset=0;for(let j=0;j<n;j++)offset+=p[j]*v[n-j];
      for(const y of [-1,0,1]) {
        Y[n]=y;p[n]=y-offset;prefix(n+1);
      }
    }
  }
  prefix(1);
  return {k,limit,inspected,testedPrefixes:singular,checks,longest,maximumShifted,shiftedWitness,levels,survivor};
}
if(typeof module!=="undefined"){
  module.exports={testObstruction};
  if(require.main===module){
    const k=Number(process.argv[2]||8);
    console.log(JSON.stringify(testObstruction(k),null,2));
  }
}
