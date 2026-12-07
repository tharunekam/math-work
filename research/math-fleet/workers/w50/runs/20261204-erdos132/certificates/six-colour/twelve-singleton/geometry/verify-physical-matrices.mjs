// Independent oriented-edge replay of all 444 anchored singleton gluings.
import {readFileSync} from "node:fs";
const source = JSON.parse(readFileSync(process.argv[2],"utf8"));
const rows = n => Object.entries(source.cards[n]).flatMap(([shape, cards]) =>
  cards.map(([signatures,rim])=>({shape,signatures,rim:[...rim].map(Number)})));
const exactKey = c => JSON.stringify([c.shape,c.signatures,c.rim]);
const corner = n => [125,25,5,1].map(d=>Math.floor(n/d)%5);
const lengthAt = (c,i,j) => c.rim[Math.max(i,j)*(Math.max(i,j)-1)/2+Math.min(i,j)];
const boxes = new Map(rows(10).map(c=>[exactKey(c),{c,origins:[]}]));
const data = rows(11);
for (const [id,c] of data.entries()) for (let k=0;k<7;k++) {
  const keep = [0,1,2,3,4,5,6].filter(i=>i!==k);
  const face = {shape:c.shape,signatures:keep.map(i=>c.signatures[i]),
    rim:keep.flatMap(j=>keep.filter(i=>i<j).map(i=>lengthAt(c,i,j)))};
  boxes.get(exactKey(face)).origins.push({id,k,word:[...corner(c.signatures[k]),...keep.map(j=>lengthAt(c,j,k))]});
}
const profiles = {}, rareCountHistogram = {};
let n=0,rev=0,faces=0;
for(const {c,origins} of boxes.values()){
  faces+=origins.length;
  for(let i=0;i<origins.length;i++)for(let j=i+1;j<origins.length;j++) {
    const left = origins[i].word, right = origins[j].word;
    if(JSON.stringify(left)===JSON.stringify(right))throw Error("ambiguous spokes");
    const h=Array.from({length:12},()=>Array(12).fill(-1));
    const set=(a,b,v)=>{if(a===b||h[a][b]!==-1||!(0<=v&&v<6))throw Error("edge");h[a][b]=h[b][a]=v};
    let z=0;
    for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)set(a,b,Number(c.shape[z++]));
    for(let a=0;a<6;a++)for(let b=0;b<4;b++)set(a+4,b,corner(c.signatures[a])[b]);
    for(let b=0;b<6;b++)for(let a=0;a<b;a++)set(a+4,b+4,lengthAt(c,a,b));
    for(let a=0;a<10;a++){set(a,10,left[a]);set(a,11,right[a]);}
    set(10,11,5);
    const ordered=[0,0,0,0,0,0];
    for(let a=0;a<12;a++)for(let b=0;b<12;b++)if(a!==b){
       if(h[a][b]<0)throw Error("missing oriented edge");
       ordered[h[a][b]]++;rev++;
    }
    if(ordered.some(x=>x%2))throw Error("odd edge orbit");
    const un=ordered.map(x=>x/2).sort((a,b)=>a-b);
    const key=un.join(",");
    profiles[key]=(profiles[key]||0)+1;
    const R=un.filter(x=>x>0&&x<=12).length;
    rareCountHistogram[R]=(rareCountHistogram[R]||0)+1;
    if(R!==4||un[0]!==1||un.reduce((a,b)=>a+b,0)!==66)throw Error("threshold");
    n++;
  }
}
const result={input_cards:data.length,pointed_restrictions:faces,base_cards:boxes.size,
  distinct_gluings:n,ordered_edges_verified:rev,rare_counts:rareCountHistogram,spectra:profiles};
if(data.length!==123||faces!==861||n!==444||rev!==58608)throw Error("audit universe");
console.log(JSON.stringify(result,null,2));
