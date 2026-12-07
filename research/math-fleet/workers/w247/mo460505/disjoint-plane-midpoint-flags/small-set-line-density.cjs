'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');

const pop=m=>{let n=0;for(;m;m&=m-1)++n;return n;};
const mask=p=>p.reduce((s,x)=>s|(1<<x),0);
function verify(){
  const pencilTypes=new Map(),tight=new Map(),maxInside=Array(14).fill(0);
  for(const [type,M] of models.entries()){
    for(const line of M.lines){
      const outside=Array.from({length:13},(_,i)=>i).filter(x=>!line.includes(x));
      const minimum=Array(11).fill(31);
      for(let selected=0;selected<1024;selected++){
        const size=pop(selected);let boundary=0;
        for(let i=0;i<10;i++)if(selected&(1<<i))for(const p of line){
          const partner=outside.indexOf(M.op[outside[i]][p]);
          assert.notEqual(partner,-1);
          if(!(selected&(1<<partner)))++boundary;
        }
        minimum[size]=Math.min(minimum[size],boundary);
      }
      for(let k=0;k<=5;k++)assert.ok(minimum[k]>=k);
      const key=minimum.join(',');pencilTypes.set(key,1+(pencilTypes.get(key)||0));
    }
    const encoded=M.lines.map(mask);
    for(let S=0;S<8192;S++){
      const size=pop(S),lines=encoded.filter(L=>(S&L)===L);
      maxInside[size]=Math.max(maxInside[size],lines.length);
      if(size<4||size>8||!lines.length)continue;
      const deg=Array(13).fill(0);
      for(const L of lines)for(let bits=L;bits;bits&=bits-1)++deg[31-Math.clz32(bits&-bits)];
      if(!lines.every(L=>deg.reduce((s,r,p)=>s+(L&(1<<p)?r:0),0)===size))continue;
      const seq=deg.filter((_,p)=>S&(1<<p)).sort((a,b)=>a-b);
      const key=[size,lines.length,seq.join('')].join(':');
      if(!tight.has(key))tight.set(key,[0,0]);
      tight.get(key)[type]++;
      if(size===7){
        const pasches=lines.filter((_,skip)=>{
          const ds=Array(13).fill(0);
          lines.forEach((L,j)=>{if(j!==skip)for(let v=0;v<13;v++)if(L&(1<<v))ds[v]++;});
          return ds.filter(d=>d===2).length===6;
        });
        assert.equal(pasches.length,1);
      }
    }
  }
  assert.deepEqual(Object.fromEntries(pencilTypes),{
    '0,3,4,3,4,5,4,3,4,3,0':49, '0,3,4,5,4,5,4,5,4,3,0':3});
  assert.deepEqual(Object.fromEntries(tight),{'6:4:222222':[13,8],'7:5:1222233':[39,24]});
  assert.deepEqual(maxInside.slice(9),[8,11,15,20,26]);
  const upper=maxInside.slice(9).map((a,i)=>a+(6-i)*(5-i)/2);
  assert.deepEqual(upper,[23,21,21,23,27]);
  return {pencilTypes:Object.fromEntries(pencilTypes),tightPlaneSections:Object.fromEntries(tight),
    upperByLargestPlaneIntersection9Through13:upper, maximumFifteenPointLines:27,
    upperWithoutThirteenPointPlane:24};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={verify};
