const fs = require("node:fs");
const path = require("node:path");
const {fastEnumerateHalf} = require("./enumerate-free-halves.cjs");

function prefixWitnessFactory(caps){const trs=[];for(let i=45;i<=66;i++){const a=[];for(let d=i-44;3*d<=i;d++){let lo=0,hi=0;for(let k=1;k<=3;k++){const j=i-k*d;if(j<32)lo|=1<<j;else hi|=1<<(j-32);}a.push([lo,hi]);}trs.push(a);}return word=>{const l=word|0,h=Math.floor(word/2**32);let forced=0,cap=45,bestK=0,forced21=0;for(let k=1;k<=45;k++){if(k<=22)for(const [a,b] of trs[k-1]){if((l&a)===a&&(h&b)===b){forced++;break;}}if(k===21)forced21=forced;const tail=45-k,v=k-forced+(tail<=29?caps[tail]:tail);if(v<cap){cap=v;bestK=k;}}return{cap,k:bestK,forced21};};}

function simplePartitions(caps) {
 const triples=Array.from({length:45},(_,j)=>{const i=j+45,list=[];for(let d=i-44;3*d<=i;d++){let low=0,high=0;for(let t=1;t<=3;t++){const k=i-t*d;if(k<32)low|=1<<k;else high|=1<<(k-32);}list.push([low,high]);}return list;});
 const best=new Uint8Array(46),step=new Uint8Array(45),bank=[4,7,12,14,16,18,20,22,24,26,29];
 return (word,withPieces=false)=>{let remaining=-1;const l=word|0,h=Math.floor(word/2**32);
 for(let j=0;j<22;j++){for(const [a,b] of triples[j])if((l&a)===a&&(h&b)===b){remaining&=~(1<<j);break;}}
 for(let i=44;i>=0;i--){let min=best[i+1]+Number(i>=22||((remaining>>>i)&1)!==0),w=1;for(const k of bank){if(i+k>45)break;const v=caps[k]+best[i+k];if(v<min){min=v;w=k;}}step[i]=w;best[i]=min;}
 if(!withPieces)return best[0];const pieces=[];for(let i=0;i<45;i+=step[i])pieces.push(step[i]);return {cap:best[0],pieces};
 };
}

const caps = JSON.parse(fs.readFileSync(path.join(__dirname, "../integral-cover/interval-capacities-through-45.json"), "utf8")).rows.map(row => row.cap);
const forced = prefixWitnessFactory(caps);
const partition = simplePartitions(caps);
const front = {}, chunks = {}, cuts = {}, strongest = [];
const enumeration = fastEnumerateHalf(45, 22, caps, word => {
  const a = forced(word), b = partition(word);
  if (b > a.cap) throw Error("the partition bound missed its single-cut special case");
  front[a.cap] = (front[a.cap] || 0) + 1;
  chunks[b] = (chunks[b] || 0) + 1;
  if (a.cap <= 18) cuts[a.k] = (cuts[a.k] || 0) + 1;
  if (a.cap === 14) strongest.push(word);
});
console.log(JSON.stringify({enumeration, front, chunks, cuts, strongest}, null, 2));
