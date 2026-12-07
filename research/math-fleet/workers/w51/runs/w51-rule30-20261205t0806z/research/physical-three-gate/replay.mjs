import assert from 'node:assert/strict'

const limit = 5000
let row=1n
const data=[]
const cols=[-3,-2,-1,0,1]
for(let t=0;t<=limit;t++){
  data.push(cols.map(i=>t+i<0?0:Number((row>>BigInt(t+i))&1n)))
  row=(row<<2n)^((row<<1n)|row)
}
let windows=0,codedTriples=0,maximumBlocks=0,cutComparisons=0
const examples=[]
row=1n
for(let T=0;T+6<=limit;T++){
  if(T>=3){
    let n=0
    while(T+3*n+3<=limit && data[T+3*n][3]===0 && data[T+3*n+1][3]===1 && data[T+3*n+2][3]===1 && data[T+3*n+3][3]===0) n++
    if(n>=2){
      windows++
      maximumBlocks=Math.max(maximumBlocks,n)
      let west=0n
      for(let j=0;j<T-2;j++) west |= ((row>>BigInt(T-3-j))&1n)<<BigInt(j)
      assert.equal(west.toString(2).length,T-2)
      const trace=[]
      for(let t=0;t<=3*(n-1);t++){
        assert.equal(Number(west&1n),data[T+t][0])
        trace.push(Number(west&1n))
        west=(west>>1n)^(west|2n*west)
        cutComparisons++
      }
      const gates=[]
      for(let k=0;k<n-1;k++){
        const b=data[T+3*(k+1)][4]
        gates.push(b)
        assert.deepEqual(trace.slice(3*k+1,3*k+4),[b,b,1-b])
        codedTriples++
      }
      if(examples.length<8) examples.push({T,closed011Blocks:n,gates:gates.join('')})
    }
  }
  row=(row<<2n)^((row<<1n)|row)
}
console.log(JSON.stringify({limit,windows,codedTriples,cutComparisons,maximumBlocks,examples,
  scope:'Direct physical finite checks of the singleton coordinates, the shifted white-wall cut and the gate alignment.'},null,2))
