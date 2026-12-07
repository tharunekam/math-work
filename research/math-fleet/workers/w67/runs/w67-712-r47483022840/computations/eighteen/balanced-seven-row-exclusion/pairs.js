function checkPair(a,b) {
 const p=[46,47],hd=[2,4],sd=[44,43],max=[36,37],ok=[];
 for(let c=0;c<=12;c++)for(let l=0;l<=Math.min(hd[a],hd[b]);l++){
  const e=217-p[a]-p[b]+c,h=14-hd[a]-hd[b]+l;
  if(c+l>12||p[a]-c>max[b]||203-sd[a]-sd[b]+c-l>124)continue;
  if(h<=11&&e>=135||h<=9&&e>=133)continue;
  ok.push([c,l,e,h]);
 }
 return ok;
}
const spectrum={};for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){const s=checkPair(a,b);if(a===1&&s.length||a===0&&s.some(x=>x[1]!==2))throw Error('unexpected outsider');spectrum[a+'/'+b]=s;}
const degreeHistograms=[];function go(d,n,f,row){if(d===7){if(!n&&f===133)degreeHistograms.push(row);return;}for(let k=0;k<=n;k++)go(d+1,n-k,f+k*d*(d-1)/2,row.concat(k));}
go(2,14,0,[]);if(degreeHistograms.length!==20)throw Error('histograms');console.log(JSON.stringify({spectrum,degreeHistograms},null,2));
