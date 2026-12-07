function replayOriginal(rows,guard,raw){
 if(raw.length%2)throw Error('partial word');
 const pair=Array.from({length:279},()=>[]),third=new Int16Array(279*279*3),tn=new Uint8Array(279*279),p=[],units=[];
 for(const c of rows){if(c[0]>0){if(c.some(v=>v<=0))throw Error('mixed');p.push(c);continue}
  const a=c.map(x=>-x);if(a.length===1)units.push(a[0]);else if(a.length===2){pair[a[0]].push(a[1]);pair[a[1]].push(a[0])}
  else if(a.length===3){for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){const k=279*a[i]+a[j];if(tn[k]>=3)throw Error('triple inventory');third[3*k+tn[k]++]=a[3-i-j]}}
  else throw Error('unexpected geometry');
 }
 const color=new Int8Array(279),red=new Int16Array(279),blue=new Int16Array(279);let nr=0,nb=0,word=0,conflicts=0,forced=0,branches=0,height=0;
 function negative(x){if(color[x]===-1)return;if(color[x]===1)throw Error('contradictory original marks');color[x]=-1;blue[nb++]=x}
 function positive(x){if(color[x]!==0)throw Error('invalid initial/source red');color[x]=1;for(const y of pair[x])negative(y);for(let j=0;j<nr;j++){const i=279*x+red[j];for(let t=0;t<tn[i];t++)negative(third[3*i+t])}red[nr++]=x}
 function undo(b){while(nb>b)color[blue[--nb]]=0}
 for(let x of units)negative(x);for(let x of guard)if(x<0)negative(-x);for(let x of guard)if(x>0)positive(x);
 function visit(depth){if(2*word>=raw.length)throw Error('open source branch at '+word);height=Math.max(height,depth);const ix=(raw[2*word]|raw[2*word+1]<<8)-1;word++;const row=p[ix];if(!row)throw Error('undefined original ordinal');for(let x of row)if(color[x]===1)throw Error('row satisfied at '+word);
  const start=nb;let ct=0;for(let j=0;j<row.length;j++){const x=row[j];if(color[x]===-1)continue;ct++;const nested=nb;positive(x);visit(depth+1);if(red[--nr]!==x)throw Error('stack');color[x]=0;undo(nested);negative(x)}
  undo(start);if(ct===0)conflicts++;else if(ct===1)forced++;else branches++
 }
 visit(1);if(2*word!==raw.length)throw Error('trailing original ordinals');return {nodes:word,conflicts,forced,branches,height}
}
if (typeof module !== 'undefined') module.exports = replayOriginal;
