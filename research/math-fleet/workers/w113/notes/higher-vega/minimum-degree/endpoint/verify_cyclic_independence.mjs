import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';

function checkIndependence() {
  const need=(v,m)=>{if(!v)throw Error(m);};
  const subsets=Array.from({length:64},(_,x)=>Array.from({length:6},(_,j)=>(x>>j)&1));
  const first=Array.from({length:64},(_,i)=>i);
  const internal=subsets.map(v=>v.reduce((s,b,j)=>s+Number(b===v[(j+1)%6]),0));
  const pure=subsets.map(v=>v.slice(0,3).every((b,j)=>b===v[j+3]));
  const maj=subsets.map(v=>Number(v[0]+v[1]+v[2]>=2));
  const minority=subsets.map((v,i)=>v.slice(0,3).findIndex(b=>b!==maj[i]));
  const cross=subsets.map(a=>subsets.map(b=>a.reduce((s,z,j)=>s+Number(z===b[(j+1)%6])+Number(z===b[(j+4)%6]),0)));
  for(let i=0;i<64;i++)for(let j=0;j<64;j++){
    const v=cross[i][j];
    if(internal[i]===0||internal[j]===0)need(v===6,'alternating to any column');
    if(!pure[i]||!pure[j])need(v>=2,'nonpure lower');
    if(pure[i]&&pure[j]){
      need(v%4===0,'pure multiples of four');
      if(maj[i]===maj[j])need(v>=4,'pure equal majorities');
      if(minority[i]>=0&&minority[j]>=0&&maj[i]!==maj[j])
        need((v===0) === (minority[j]===(minority[i]+1)%3),'zero cross forces minority shift');
    }
  }
  const independent=first.filter(i=>subsets[i].every((b,h)=>!b||!subsets[i][(h+1)%6]));
  const count=subsets.map(v=>v.reduce((a,b)=>a+b,0));
  const indcross=subsets.map(a=>subsets.map(b=>a.reduce((s,z,j)=>s+z*(b[(j+1)%6]+b[(j+4)%6]),0)));
  const good=first.filter(i=>pure[i]&&minority[i]>=0);
  let words=0,compatible=0;
  function phases(a,k){
    if(a.length===k){
      words++;
      const justified=a.every((x,i)=>a.slice(i+1).every(y=>cross[x][y]===(maj[x]===maj[y]?4:0)));
      if(justified){
        compatible++;
        const runs=1+a.slice(1).filter((x,i)=>maj[x]!==maj[a[i]]).length;
        need(runs<=3,'no four majority runs');
      }
      return;
    }
    for(const v of good)phases([...a,v],k);
  }
  for(let k=1;k<=7;k++)phases([],k);
  const profiles=[];
  for(let a=1;a<=9;a++)for(let b=1;b<=a;b++)profiles.push([a,b]);
  for(const row of [[1,1,1],[4,3,2],[5,4,2],[3,2,1],[4,2,1],[6,3,2],[7,2,1],[8,1,1],[3,3,2],[9,3,1]])profiles.push(row);
  let checkedIndependent=0,checkedCuts=0,equalities=0,strict=0;
  const examples=[];
  for(const w of profiles){
    const S=w.reduce((a,b)=>a+b,0),P=Math.max(...w);let alpha=0,minMono=Infinity,best=[];
    function indep(path,mass){
      if(path.length===w.length){alpha=Math.max(alpha,mass);checkedIndependent++;return;}
      for(const v of independent)if(path.every(x=>indcross[x][v]===0))
        indep([...path,v],mass+w[path.length]*count[v]);
    }
    indep([],0);
    need(alpha===Math.max(2*S,3*P),'actual maximum weighted independent set');
    if(3*P>2*S)continue;
    function cuts(path,mono){
      const j=path.length;
      if(j===w.length){
        checkedCuts++;
        need(mono>=S*S,'raw all-cut lower');
        if(mono<minMono){minMono=mono;best=path;}
        return;
      }
      for(const v of first){
        let next=mono+w[j]*w[j]*internal[v];
        for(let i=0;i<j;i++)next+=w[i]*w[j]*cross[path[i]][v];
        cuts([...path,v],next);
      }
    }
    cuts([],0);
    let block=false;
    for(let start=0;start<w.length;start++){
      let sum=0;
      for(let n=0;n<w.length;n++){sum+=w[(start+n)%w.length];if(2*sum===S)block=true;}
    }
    need((minMono===S*S)===block,'equality iff consecutive half-block');
    if(block){
      equalities++;let selected=0;for(let j=0;j<w.length;j++)selected+=w[j]*count[best[j]];
      need(selected===3*S,'all equality cuts already balanced');
    }else strict++;
    examples.push({columns:w,independence:alpha,minimum_monochromatic:minMono,half_block:block});
  }
  return {two_column_cut_patterns:4096,pure_ordered_words:words,compatible_pure_words:compatible,
    weighted_profiles:profiles.length,independent_patterns:checkedIndependent,binary_physical_cuts:checkedCuts,
    equality_profiles:equalities,strict_profiles:strict,examples};
}
const r=checkIndependence();
r.source_sha256=createHash('sha256').update(readFileSync(new URL(import.meta.url))).digest('hex');
console.log(JSON.stringify(r));
