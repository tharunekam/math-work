'use strict';

const assert=require('node:assert/strict');
function indices(word){
  const ans=[];
  for(let i=0;word;i++,word>>>=1) if(word&1) ans.push(i);
  return ans;
}
function runs(bits){
  const result=[];
  for(const a of bits){
    const last=result.at(-1);
    if(last&&last[1]+1===a) last[1]=a;
    else result.push([a,a]);
  }
  return result;
}
function verify(maxWidth=18){
  if(maxWidth>26||maxWidth<5) throw Error('Unsupported control size.');
  let masks=0, closeGaps=0, carries=0, largestCarryCount=0;
  let possibleExtraCounts=0, directCounts=0;
  for(let word=1;word<(1<<maxWidth);word+=2){
    const bits=indices(word), n=bits.length;
    if(n<5||n%2===0) continue;
    const blocks=runs(bits), R=bits.at(-1)+1, normP=indices(3*word);
    const raw=new Map(), add=a=>raw.set(a,(raw.get(a)||0)+1);
    let singles=0, shortGaps=0, singletonSum=0;
    for(const [i,[a,b]] of blocks.entries()){
      if(i&&blocks[i-1][1]+2===a) ++shortGaps;
      add(a);
      if(a===b){add(a+1);singles++;singletonSum+=a+R;}
      else {for(let j=a+2;j<=b;j++) add(j);add(b+2);}
    }
    const normalized=[], nextStarts=new Set(blocks.slice(1).filter(([a],i)=>blocks[i][1]+2===a).map(x=>x[0]));
    const possibleSeconds=new Set(blocks.filter(([a,b])=>a===b&&nextStarts.has(a)).map(x=>x[0]+1));
    let carry=0, actual=0, carrySum=0;
    for(let i=0;i<=maxWidth+2;i++){
      const value=(raw.get(i)||0)+carry;
      assert.ok(value<=3);
      if(value%2) normalized.push(i);
      carry=value>>1;
      if(carry){actual++;carrySum+=R+i-1;assert.ok(nextStarts.has(i)||possibleSeconds.has(i));}
    }
    assert.equal(carry,0);assert.deepEqual(normalized,normP);
    const g=n+singles-normP.length;
    assert.equal(actual,g);assert.ok(g<=shortGaps+singles&&g<=2*shortGaps);
    const sum=arr=>arr.reduce((s,a)=>s+R+a,0);
    assert.equal(sum(normP)-sum(bits),n+singletonSum-carrySum);
    for(let h=0;h<=g+1;h++){
      const c=normP.length+h;
      if(singles+2*h>=2*g){
        assert.ok(c>=n&&sum(normP)+(2*R+2)*h-sum(bits)>=n);
        directCounts++;
      } else {
        const defect=Math.abs(c-(n+2));
        assert.ok(defect<=g+2&&defect<=blocks.length+2);
        assert.ok(R>=n+defect-2);
        assert.ok(Math.max(c,n+2)<=n+Math.min(g,blocks.length)+2);
        possibleExtraCounts++;
      }
    }
    ++masks;closeGaps+=shortGaps;carries+=g;largestCarryCount=Math.max(largestCarryCount,g);
  }
  const n0=10000002n;
  const bound=468747n,d=bound+2n,N=n0+d;
  assert.ok(N**3n<2n**70n);
  assert.ok(d+1n<2n**19n);
  assert.ok(64n*d+63n<3n*n0);
  assert.ok(N>=2n*d);
  const threshold={bound:Number(bound),N_cubed:String(N**3n),
    three_log_bound:String(64n*d+63n),three_n:String(3n*n0)};
  return {maxWidth,masks,closeGaps,carries,largestCarryCount,directCounts,possibleExtraCounts,
    threshold,power_70:String(2n**70n)};
}
module.exports={verify};
if(require.main===module) console.log(JSON.stringify(verify(),null,2));
