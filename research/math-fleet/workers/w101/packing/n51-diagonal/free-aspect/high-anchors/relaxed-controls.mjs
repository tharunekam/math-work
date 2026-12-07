export function testRelaxedHigh(solve){
 let seed=371,comparisons=0,residues=0;
 const rand=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>10)%n;};
 for(let trial=0;trial<80;trial++){
  const n=(trial%2)?64:39,t=n-6, upper=((1n<<BigInt(n))-1n)^((1n<<BigInt(t))-1n);
  const target=(1n<<BigInt(n))-1n,map=new Set();
  for(let i=0;i<13;i++){
   let m=0n;for(let k=0;k<10;k++)if(rand(6)===0)m|=1n<<BigInt(k<4?k:t+k-4);
   if(m&upper)map.add(m);
  }
  const rows=[...map], words=Array.from({length:4},(_,l)=>Uint32Array.from(rows,m=>Number((m>>BigInt(32*l))&4294967295n)));
  const archive={columns:()=>({size:rows.length,words,value:i=>rows[i]})};
  for(let budget=0;budget<=3;budget++){
   const expected=new Set();
   function slow(i,used){
    if(i===rows.length){let n=0;for(let x=(target^used)&upper;x;x&=x-1n)n++;if(n<=budget)expected.add((target^used).toString(16));return;}
    slow(i+1,used);if(!(used&rows[i]))slow(i+1,used|rows[i]);
   }
   slow(0,0n);const ans=solve(archive,n,t,budget);
   if(ans.complements.length!==expected.size||ans.complements.some(([r,path])=>!expected.has(r)||path.reduce((z,m)=>z|BigInt("0x"+m),BigInt("0x"+r))!==target))throw Error("Relaxed high-coverage mismatch");
   comparisons++;residues+=expected.size;
  }
 }
 return {comparisons,matchedResidues:residues};
}