'use strict';
function check(roots,details=false){
 const vertices=n=>Array.from({length:n},(_,i)=>i),edge=(n,i,j)=>i<j?i*(2*n-i-1)/2+j-i-1:j*(2*n-j-1)/2+i-j-1;
 const pairs=s=>s.flatMap((v,i)=>s.slice(i+1).map(w=>[v,w])),slots=(n,s)=>pairs(s).map(([i,j])=>edge(n,i,j));
 const seven=vertices(7),eight=vertices(8),e7=pairs(seven);
 const sevenInEight=eight.map(i=>slots(8,eight.filter(j=>j!==i)));
 const freq=w=>{const a=[0,0,0,0,0];for(const c of w)a[c]++;return a;},hist=(a,k)=>a.reduce((s,n)=>s+(n>0&&n<=k),0);
 const word=(r,stars,cross)=>pairs(vertices(6+stars.length)).map(([i,j])=>j<6?+r.base[edge(6,i,j)]:i<6?Math.floor(stars[j-6]/5**i)%5:+cross[edge(stars.length,i-6,j-6)]);
 const rawHeavy=[],extra=[],out=[],rows=[],totals={sevenHeavy:0,eightHeavy:0,eightSparse:0,eightNew:0,full:0,leastRare:5};
 for(const [r,b] of roots.entries()){
  const h0=freq([...b.base].map(Number)),good=b.stars.slice().sort((a,b)=>a-b);
  const pairData=new Map();for(let [x,y,c] of b.pairs){if(y<x)[x,y]=[y,x];const key=x+'.'+y;if(!pairData.has(key))pairData.set(key,[]);pairData.get(key).push(c);}
  // A local heavy singleton is handled without a cap on the eleven-point parent.
  let heavy=0;for(let a=0;a<15625;a++){let h=h0.slice(),k=a;for(let i=0;i<6;i++,k=Math.floor(k/5))h[k%5]++;
   if(h.some(v=>v===0)||h.every(v=>v<=13))continue;
   const c=h.findIndex(v=>v>13),w=word(b,[a],[]);let found=false;
   for(const [i,j] of e7){const shared=seven.filter(k=>k!==i&&k!==j&&w[edge(7,i,k)]===c&&w[edge(7,j,k)]===c);
    if(shared.length>=3){if(details)rawHeavy.push([r,a,c,i,j,...shared.slice(0,3)]);found=true;break;}}
   if(!found)throw Error('unexplained 7-site heavy hue');heavy++;
  }totals.sevenHeavy+=heavy;
  let newPairs=0;for(const [x,y] of pairs(good))for(let c=0;c<5;c++){let w=word(b,[x,y],[c]),h=freq(w);
   if(h.every(v=>v<=13))continue;totals.eightHeavy++;
   if(sevenInEight.some(sl=>sl.reduce((m,e)=>m|1<<w[e],0)!==31)){totals.eightSparse++;continue;}
   const key=x+'.'+y;if(!pairData.has(key))pairData.set(key,[]);if(pairData.get(key).includes(c))throw Error('new heavy pair already old');
   pairData.get(key).push(c);extra.push([r,x,y,c,h]);newPairs++;
  }totals.eightNew+=newPairs;
  const cliques=[0,0,0,0,0,0];function visit(ss,pos){
   cliques[ss.length]++;
   if(ss.length===5){
    const opts=pairs(ss).map(([x,y])=>pairData.get(x+'.'+y));
    function complete(cs){if(cs.length<10){for(const c of opts[cs.length])complete([...cs,c]);return;}
     const h=freq(word(b,ss,cs)),rare=hist(h,11);if(rare<2)throw Error('unhandled one-rare eleven-word');
     if(details)out.push([r,ss,cs,h]);totals.full++;totals.leastRare=Math.min(totals.leastRare,rare);
    }complete([]);return;
   }
   for(let j=pos;j<good.length;j++){const x=good[j];if(ss.every(y=>pairData.has(y+'.'+x)))visit([...ss,x],j+1);}
  }visit([],0);rows.push({root:r,heavy,seeds:good.length,newPairs,cliques});
 }
 if(roots.length!==111||extra.length!==1||totals.full!==180)throw Error('source inventory changed');
 return {totals,cliques:rows[0].cliques.map((_,i)=>rows.reduce((v,r)=>v+r.cliques[i],0)),extra,rows,
   ...(details?{impossibleSevenStars:rawHeavy,finalWords:out}:{})};
}
module.exports=check;
if(require.main===module){const fs=require('node:fs'),path=require('node:path'),b=JSON.parse(fs.readFileSync(path.join(__dirname,'six-pin-banks.json'),'utf8'));
 console.log(JSON.stringify(check(b,process.argv.includes('--full'))));}
