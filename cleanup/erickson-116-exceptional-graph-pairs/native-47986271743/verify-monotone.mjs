// Independent finite-spectrum verification. Original witness construction: @ordinarybob and W842 contributors.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function verify(rows){
  const check=(ok,msg)=>{if(!ok)throw Error(msg)};
  const tri=n=>n*(n-1)/2;
  let slices=0, evaluations=0, prefixes=0;const summary=[];
  check(rows.length===116&&new Set(rows.map(([m,c])=>`${m},${c}`)).size===116,"116 distinct pairs");
  for(const [m,c,a,b,d,code] of rows){
    const dims=[a,b,d], modes=Array.from({length:9},(_,i)=>Math.floor(code/3**i)%3);
    check(dims.every(x=>Number.isSafeInteger(x)&&x>=0)&&Number.isSafeInteger(code)&&code>=0&&code<3**9,"invalid parameters");
    const p=(x,y,z)=>{
      evaluations++;
      const v=[tri(x),x,tri(y),y,tri(z),z,x*y,x*z,y*z];
      return v.reduce((s,n,i)=>s+(modes[i]===2?n:modes[i]===1&&n>0?1:0),1);
    };
    check(p(...dims)===c,"full palette mismatch");
    // Fix the two shorter dimensions; every summand is nondecreasing in the remaining coordinate.
    const order=[0,1,2].sort((i,j)=>dims[i]-dims[j]);
    const [i,j,k]=order; let local=0; let point=[0,0,0];
    for(let u=0;u<=dims[i];u++)for(let v=0;v<=dims[j];v++){
      point[i]=u;point[j]=v;
      let lo=0,hi=dims[k]+1;
      while(lo<hi){
        let mid=Math.floor((lo+hi)/2);
        point[k]=mid;
        if(p(...point)<m)lo=mid+1;else hi=mid;
      }
      if(lo<=dims[k]){
        point[k]=lo;
        check(p(...point)>m,`forbidden palette ${m},${c} at ${point}`);
      }
      local++;
    }
    slices+=local;prefixes+=(a+1)*(b+1)*(d+1);
    summary.push({m,c,dimensions:dims,binary_search_coordinate:k,slices:local});
  }
  check(prefixes===2474410,"prefix count mismatch");
  return {pairs:rows.length,prefixes,slices,palette_evaluations:evaluations,summary};
}
const raw=readFileSync(process.argv[2]);
if(createHash('sha256').update(raw).digest('hex')!=='633f0b4ae65c36bd058d97ed2af0345e7dac53d868333fb5d8e0507cd6e8c8f2')throw Error('wrong original witness bytes');
console.log(JSON.stringify(verify(JSON.parse(raw).graphs),null,2));
