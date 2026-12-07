export function searchLabelOrders(side, original, orders, freeLabel, gate, options = {}) {
  const count=original.length-1, old=original.slice(0,-1);
  const available=original.filter(k=>k!==freeLabel).sort((a,b)=>a-b);
  const ranking=old.map((k,i)=>[k,i]).sort((a,b)=>a[0]-b[0]);
  let labels=Array(count);
  ranking.forEach(([,slot],i)=>{labels[slot]=available[i];});
  if(options.initial)labels=options.initial.slice();
  const source=labels.slice(), cuts=[], keys=new Set(),seen=new Set(),answers=[];
  const contributions=Array.from({length:count},()=>[]);
  const tabu=new Int32Array(count*count).fill(-300);
  let randomState=(options.seed??1)>>>0;
  const random=()=>{randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;return randomState/4294967296;};
  const threshold=side-(options.margin??0);
  let values=[],best=null,moves=0,pathChecks=0,coreChecks=0;
  const started=Date.now();
  function longest(axis) {
    const graph=orders[axis],end=Array(count).fill(0),previous=Array(count).fill(-1);
    for(const tile of graph.order){
      let maximum=0;
      for(const predecessor of graph.input[tile])if(end[predecessor]>maximum){
        maximum=end[predecessor];previous[tile]=predecessor;
      }
      end[tile]=maximum+labels[tile];
    }
    let last=0;for(let i=1;i<count;i++)if(end[i]>end[last])last=i;
    const path=[];for(let i=last;i>=0;i=previous[i])path.push(i);
    return{extent:end[last],path:path.reverse()};
  }
  function value(cut){return cut.reduce((sum,slot)=>sum+labels[slot],-threshold);}
  function energy(){return values.reduce((sum,v)=>sum+Math.max(0,v)**2,0);}
  function saveBest(){const score=energy();if(!best||best.cuts!==cuts.length||score<best.energy)best={energy:score,labels:labels.slice(),cuts:cuts.length,move:moves};}
  function add(cut){
    const key=cut.slice().sort((a,b)=>a-b).join(",");
    if(keys.has(key))return;
    keys.add(key);const index=cuts.length;cuts.push(cut);
    for(const slot of cut)contributions[slot].push(index);
    values.push(value(cut));
  }
  function swap(a,b){[labels[a],labels[b]]=[labels[b],labels[a]];values=cuts.map(value);}
  while(moves<(options.moves??5000)&&Date.now()-started<(options.milliseconds??10000)){
    if(values.every(v=>v<=0)){
      const candidates=[longest(0),longest(1)];pathChecks++;
      for(const r of candidates)if(r.extent>threshold)add(r.path);
      if(candidates.every(r=>r.extent<=threshold)){
        const complete=[...labels,freeLabel],key=complete.join(",");
        if(!seen.has(key)){
          seen.add(key);coreChecks++;
          const r=gate(side,complete,orders);
          if(r.status==="lattice_survives"){
            answers.push({labels:complete,translations:r.total,examples:r.choices,extents:candidates.map(x=>x.extent)});
            if(answers.length>=(options.answers??16))break;
          }
        }
        for(let i=0;i<(options.kick??3);i++)swap(Math.floor(random()*count),Math.floor(random()*count));
        moves++;continue;
      }
      saveBest();
    }
    let worst=0;
    for(let i=1;i<values.length;i++)if(values[i]>values[worst])worst=i;
    let chosen=null,bestDelta=Infinity;
    const visited=new Set();
    for(const a of cuts[worst])for(let b=0;b<count;b++){
      if(a===b)continue;
      const key=Math.min(a,b)*count+Math.max(a,b);
      if(visited.has(key)||moves-tabu[key]<7)continue;
      visited.add(key);
      const change=labels[b]-labels[a];
      let delta=0;
      for(const index of contributions[a]){
        if(cuts[index].includes(b))continue;
        delta+=Math.max(0,values[index]+change)**2-Math.max(0,values[index])**2;
      }
      for(const index of contributions[b]){
        if(cuts[index].includes(a))continue;
        delta+=Math.max(0,values[index]-change)**2-Math.max(0,values[index])**2;
      }
      const guide=options.guidance??0.0001;
      delta+=guide*((labels[b]-source[a])**2+(labels[a]-source[b])**2-(labels[a]-source[a])**2-(labels[b]-source[b])**2);
      if(delta<bestDelta-1e-10||(Math.abs(delta-bestDelta)<=1e-10&&random()<0.5)){
        chosen=[a,b,key];bestDelta=delta;
      }
    }
    if(!chosen)break;
    tabu[chosen[2]]=moves;swap(chosen[0],chosen[1]);moves++;saveBest();
    if(moves%(options.restartEvery??400)===0){
      labels=best.labels.slice();values=cuts.map(value);
      for(let i=0;i<3;i++)swap(Math.floor(random()*count),Math.floor(random()*count));
    }
  }
  return{freeLabel,threshold,moves,pathChecks,coreChecks,cutCount:cuts.length,answers,best,elapsedMs:Date.now()-started};
}
