import fs from 'node:fs';
function extendAnchorDeck(data, maxSize=12) {
  const patterns=["012323","012324"];
  const index=(n,i,j)=>i*(2*n-i-1)/2+(j-i-1);
  const slot=(i,j)=>j*(j-1)/2+i;
  function keyOf(s,e){return s.join(",")+"|"+e.join("");}
  function card(s,e){return {s,e,k:keyOf(s,e)};}
  function remove(c,d){
    const old=Array.from({length:c.s.length},(_,i)=>i).filter(i=>i!==d);
    const e=[];
    for(let j=1;j<old.length;j++)for(let i=0;i<j;i++)e.push(c.e[slot(old[i],old[j])]);
    return card(old.map(i=>c.s[i]),e);
  }
  function normalized(w,n,vs){
    const edge=(i,j)=>w[index(n,Math.min(i,j),Math.max(i,j))];
    const hues=[];
    function digit(h){if(!hues.includes(h))hues.push(h);return hues.indexOf(h);}
    const sh=[];
    for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)sh.push(digit(edge(vs[i],vs[j])));
    const tag=sh.join("");
    if(!patterns.includes(tag))return null;
    for(const h of [0,1,2,3,4])digit(h);
    const outside=Array.from({length:n},(_,i)=>i).filter(i=>!vs.includes(i));
    const sig=new Map(outside.map(t=>[t,vs.reduce((k,a)=>5*k+digit(edge(t,a)),0)]));
    outside.sort((a,b)=>sig.get(a)-sig.get(b));
    const s=outside.map(t=>sig.get(t)),e=[];
    if(new Set(s).size!==s.length)throw Error("repeated admissible signature");
    for(let j=1;j<outside.length;j++)for(let i=0;i<j;i++)e.push(digit(edge(outside[i],outside[j])));
    return {tag,card:card(s,e),positions:vs.concat(outside),palette:hues};
  }
  function original(level){
    const bank=new Map(patterns.map(t=>[t,new Map()]));let occurrences=0;
    for(const [id,w] of data[level]){
      const n=level,sites=Array.from({length:n},(_,i)=>i);
      for(const a of sites)for(const b of sites)if(a!==b)
      for(const c of sites)if(c!==a&&c!==b)
      for(const d of sites)if(d!==a&&d!==b&&d!==c){
        const row=normalized(w,n,[a,b,c,d]);if(!row)continue;occurrences++;
        const group=bank.get(row.tag);
        if(group.has(row.card.k)&&group.get(row.card.k).id!==id)throw Error("different original models have the same complete anchored table");
        if(!group.has(row.card.k))group.set(row.card.k,{...row.card,id,positions:row.positions,palette:row.palette});
      }
    }
    return {bank,occurrences};
  }
  function extension(old){
    const prefix=new Map(),fresh=new Map();
    for(const c of old.values()){
      const k=remove(c,c.s.length-1).k;
      if(!prefix.has(k))prefix.set(k,[]);
      prefix.get(k).push(c);
    }
    let trials=0;
    for(const group of prefix.values())for(const a of group)for(const b of group){
      const m=a.s.length;
      if(a.s[m-1]>=b.s[m-1])continue;
      for(let edge=0;edge<5;edge++){
        trials++;
        const u=card([...a.s,b.s[m-1]],[...a.e,...b.e.slice(slot(0,m-1)),edge]);
        if(Array.from({length:u.s.length},(_,d)=>d).every(d=>old.has(remove(u,d).k)))fresh.set(u.k,u);
      }
    }
    return {cards:fresh,groups:prefix.size,trials};
  }
  function frequencies(tag,c){
    const bins=[0,0,0,0,0];
    for(const h of tag)bins[Number(h)]++;
    for(const v of c.s)for(let j=0;j<4;j++)bins[Math.floor(v/(5**j))%5]++;
    for(const h of c.e)bins[h]++;
    const n=c.s.length+4;
    if(bins.reduce((a,b)=>a+b)!==n*(n-1)/2)throw Error("edge-count conservation failed");
    return bins;
  }
  const nine=original(9),out={basis:[],steps:{},histograms:{},rarity:{},cards:{}};
  const banks=nine.bank;
  for(const tag of patterns)out.basis.push([tag,banks.get(tag).size]);
  out.sourceNineOccurrences=nine.occurrences;
  for(let n=10;n<=maxSize;n++){
    out.steps[n]={};out.histograms[n]={};out.rarity[n]={};out.cards[n]={};
    const known = n===10 && data[10] ? original(10):null;
    for(const tag of patterns){
      const {cards,groups,trials}=extension(banks.get(tag));
      banks.set(tag,cards);
      if(known){
        const expect=known.bank.get(tag);
        if(expect.size!==cards.size||[...cards.keys()].some(row=>!expect.has(row)))throw Error("ten-site positive cross-check failed");
      }
      const rows=[...cards.values()].sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0);
      out.steps[n][tag]={prefixes:groups,candidates:trials,accepted:rows.length};
      out.cards[n][tag]=rows.map(x=>[x.s,x.e.join("")]);
      for(const c of rows){
        const counts=frequencies(tag,c).sort((a,b)=>a-b);
        const freq=counts.join(",");
        out.histograms[n][freq]=(out.histograms[n][freq]||0)+1;
        const rare=counts.filter(k=>k>0&&k<=n).length;
        out.rarity[n][rare]=(out.rarity[n][rare]||0)+1;
      }
    }
  }
  return out;
}
const inputs=JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const output=extendAnchorDeck(inputs,Number(process.argv[4]||12));
fs.writeFileSync(process.argv[3],JSON.stringify(output,null,2)+'\n');
console.log(JSON.stringify({basis:output.basis,occurrences:output.sourceNineOccurrences,steps:output.steps,histograms:output.histograms,rarity:output.rarity},null,2));
