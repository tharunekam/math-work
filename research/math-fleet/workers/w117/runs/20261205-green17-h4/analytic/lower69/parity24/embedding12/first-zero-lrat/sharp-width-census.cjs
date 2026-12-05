'use strict';
function rankWidth(n,k,prefix,nodeLimit=1e9){
 const ends=[],rowHit=[],at=Array.from({length:n},()=>[]),unhit=new Int32Array(n),forbidden=new Int32Array(n),points=[],models=[];let missing=0,visits=0,firstEnd=0;
 for(let d=1;16*d<n;d++)for(let a=0;a+16*d<n;a++){const row=ends.length;ends.push(a+16*d);unhit[a+16*d]++;rowHit.push(0);for(let j=0;j<17;j++)at[a+j*d].push(row);missing++}
 const bounds=[[1,17],[2,34],[3,51],[4,62],[5,73],[6,85],[8,102]];let terminals=0,deadempty=0;
 function set(p){for(const row of at[p])if(rowHit[row]++===0){missing--;unhit[ends[row]]--}for(const a of points){const z=2*p-a;if(z<n)forbidden[z]++}points.push(p)}
 function unset(p){points.pop();for(const a of points){const z=2*p-a;if(z<n)forbidden[z]--}for(const row of at[p])if(--rowHit[row]===0){missing++;unhit[ends[row]]++}}
 function visit(previous,end){if(models.length)return;if(++visits>nodeLimit)throw Error('budget');let rank=points.length;if(rank===k){terminals++;if(missing===0)models.push([...points]);return}while(end<n&&!unhit[end])end++;
 let low=Math.max(previous+1,n-17*(k-rank)),high=Math.min(end,n-1,previous+17);
 for(const [reds,width]of bounds){const earlier=rank-reds;if(earlier>=-1)high=Math.min(high,(earlier===-1?-1:points[earlier])+width);if(k-rank===reds)low=Math.max(low,n-width)}
 if(rank<prefix.length){low=Math.max(low,prefix[rank]);high=Math.min(high,prefix[rank])}
 let found=false;for(let p=low;p<=high;p++)if(p<n&&!forbidden[p]){found=true;set(p);visit(p,end);unset(p)}if(!found)deadempty++}
 visit(-1,0);return {prefix,visits,terminals,deadempty,models}
}

if(require.main===module){const n=Number(process.argv[2]);for(let k=12;k>=2;k--){const r=rankWidth(n,k,[0,1],6000000);console.log(JSON.stringify({n,k,visits:r.visits,terminal:r.terminals,firstModel:r.models[0]||null}));if(r.models.length)break}}
