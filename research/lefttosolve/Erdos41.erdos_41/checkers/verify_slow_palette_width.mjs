function verifyB3(row) {
  const seen=new Set();
  for(let i=0;i<row.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){
    const s=row[i]+row[j]+row[k];if(seen.has(s))throw Error('triple collision');seen.add(s);
  }
  return seen.size;
}
function gaps(row) {
  const all=new Set();for(let j=0;j<row.length;j++)for(let i=0;i<j;i++)all.add(row[j]-row[i]);
  if(all.size!==row.length*(row.length-1)/2)throw Error('old gap collision');return all;
}
function stage(row,k,cutoff) {
  const d=1n+row.at(-1),B=6n*(d*BigInt(k)+row.at(-1)+cutoff)+7n,H=B**BigInt(k+1);
  const low=[],high=[];
  for(let i=1;i<=k;i++){const a=B**BigInt(i);low.push(a);high.push(H+d*BigInt(i)-a);}
  const T=low.concat(high.slice().reverse());
  const pair=T.slice(0,k).map((x,i)=>x+T[T.length-1-i]);
  if(T.some((a,i)=>i&&a<=T[i-1])||pair.some((s,i)=>s!==H+d*BigInt(i+1)))throw Error('order/support');
  const full=row.concat(T),nTriples=verifyB3(full),old=gaps(row),now=gaps(full);
  if([...now].some(x=>!old.has(x)&&x<=cutoff))throw Error('new short gap');
  const outputs=new Set();
  for(const s of pair)for(const a of full){const n=s+a;if(outputs.has(n))throw Error('pair-sum translate collision');outputs.add(n);}
  return {full,result:{k,oldSites:row.length,newSites:T.length,stageNativeGapCount:now.size,
    minimumSeparationChecked:String(cutoff),verifiedUnorderedTripleSums:nTriples,distinctTranslatedOutputs:outputs.size,
    maxSiteDigits:full.at(-1).toString().length,stepDigits:d.toString().length,
    criticalWidthDigits:(d*BigInt(k-1)).toString().length}};
}
function main(){
  let row=[0n,1n,4n,26n,38n];verifyB3(row);const result=[];
  for(const k of [3,4,6,8]){const o=stage(row,k,2n*row.at(-1)+31n);row=o.full;result.push(o.result);}
  return result;
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));