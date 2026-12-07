"use strict";
function audit(){
  const row=[0,4,7,27,32,93,137,212,355,500,667,1121,1810,3154,3692,4562,6087,8011,8822,10131,12766,14400,16604,18011,21530];
  const marking=[0,0,0,0,1,0,1,0,0,2,1,1,2,1,3,2,3,1,2,2,2,3,3,3,3];
  function run(input){
    const n=input.length,bins=Array.from({length:4},()=>[]),old=new Map(),eq=[];
    for(let i=0;i<n;i++)bins[marking[i]].push(i);
    for(const a of bins[0])for(const b of bins[1])for(const c of bins[2])for(const d of bins[3]){
      const v=[a,b,c,d],s=v.reduce((z,t)=>z+input[t],0),saved=old.get(s)||[];
      for(const w of saved){
        const mh=v.concat(w);if(new Set(mh).size!==8)throw Error("shared site");
        const h=Array.from({length:n},(_,j)=>v.filter(i=>i>=j).length-w.filter(i=>i>=j).length);
        if(h.some(x=>Math.abs(x)>3))throw Error("bad discrepancy");
        eq.push({h,m:mh.reduce((z,i)=>z|(1<<i),0),left:v,right:w})
      }
      saved.push(v);old.set(s,saved);
    }
    const hist={},afterDelete={},examples=[],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
    function index(rows,i,j,drop){
      let r=0;
      for(let u=0;u<rows.length;u++)if(!(rows[u].m&drop)){
        const x=rows[u].h;
        for(let v=u+1;v<rows.length;v++)if(!(rows[v].m&drop)){
          const y=rows[v].h;r=gcd(r,x[i]*y[j]-x[j]*y[i]);if(r===1)return 1;
        }
      }return r;
    }
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const g=index(eq,i,j,0),symbol=g?String(g):"rank below two";hist[symbol]=(hist[symbol]||0)+1;
      if(g===1){let robust=true;for(let d=0;d<n;d++)if(index(eq,i,j,1<<d)!==1){robust=false;break}
        afterDelete[robust?"all single deletions retain index one":"some single deletion loses index one"]=(afterDelete[robust?"all single deletions retain index one":"some single deletion loses index one"]||0)+1;
      }
      if(examples.length<1&&i>3&&j>i+2&&g===1){
        for(let u=0;u<eq.length&&!examples.length;u++)for(let v=u+1;v<eq.length&&!examples.length;v++)if(!(eq[u].m&eq[v].m)){
          const x=eq[u].h,y=eq[v].h,det=x[i]*y[j]-x[j]*y[i];
          if(Math.abs(det)===1){examples.push({ranks:[i+1,j+1],det,independent_disjoint_comparisons:[eq[u],eq[v]].map(e=>({left:e.left.map(a=>input[a]),right:e.right.map(a=>input[a]),vector:[e.h[i],e.h[j]]}))})}
        }
      }
    }
    return {rows:n,equations:eq.length,cut_pairs:n*(n-1)/2,index_histogram:hist,index_one_deletion:afterDelete,examples};
  }
  return {original:run(row),protected_interior_cut:run(row.map((x,i)=>i<12?x:x+5*row.at(-1)+1))};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
