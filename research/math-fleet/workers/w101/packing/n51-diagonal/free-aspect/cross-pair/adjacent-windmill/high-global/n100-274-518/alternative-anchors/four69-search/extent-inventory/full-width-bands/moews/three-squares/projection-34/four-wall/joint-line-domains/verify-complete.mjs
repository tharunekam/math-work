import {readFileSync} from 'node:fs';
const text=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const json=n=>JSON.parse(text(n));
function allFrames(envelopes){const roots=envelopes.map(codes=>new Map(codes.map(c=>[c>>1,c]))),n=roots.length,opposite=Array.from({length:n},()=>new Uint8Array(n)),corner=Array.from({length:n},()=>new Uint8Array(n));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const common=[...roots[i].keys()].filter(k=>roots[j].has(k));if(!common.length)opposite[i][j]=opposite[j][i]=1;if(common.length===1&&((roots[i].get(common[0])^1)===roots[j].get(common[0])))corner[i][j]=corner[j][i]=1;}const answer=[];for(let l=0;l<n;l++)for(let r=l+1;r<n;r++){if(!opposite[l][r])continue;const cross=[];for(let k=l+1;k<n;k++)if(corner[l][k]&&corner[r][k])cross.push(k);for(let i=0;i<cross.length;i++)for(let j=i+1;j<cross.length;j++)if(opposite[cross[i]][cross[j]])answer.push([l,r,cross[i],cross[j]]);}return answer;}
function verifyTerminal(record,envelopes,frames,surviving,groups,deeper){
  const assert=(yes,what)=>{if(!yes)throw Error(what);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const {labels}=record,side=376;
  const weights=new Array(side+1).fill(0n);weights[0]=1n;
  for (const k of labels){const before=weights.slice();for(let d=k;d<=side;d++){weights[d]+=before[d-k]+(d>k?before[d-k-1]:0n);}}
  assert(weights[side]===25431967n,"boundary coefficient");
  const mask=labels.reduce((v,k)=>v | (1n<<BigInt(k-1)),0n);
  const left=BigInt("0x"+record.firstMask),right=BigInt("0x"+record.secondMask);
  assert((left&right)===0n&&(left&mask)===0n&&(right&mask)===0n&&(left|right|mask)===(1n<<100n)-1n,"complete prefix");
  assert(labels.reduce((s,k)=>s+k*(k+1),0)===side*side,"residual area");
  for(const face of envelopes){assert(new Set(face.map(c=>c>>1)).size===face.length,"face labels");assert(face.reduce((s,c)=>s+labels[c>>1]+1-c%2,0)===side,"face length");}
  const unique=new Set(frames.map(q=>q.join(",")));
  assert(frames.length===126264&&unique.size===frames.length,"four-side frame count");
  const opposite=new Set(frames.flatMap(([a,b,c,d])=>[a*310+b,c*310+d]));
  assert(opposite.size===8987,"retained opposite pairs");
  const enumeration=allFrames(envelopes).filter(([a,b,c,d])=>opposite.has(a*310+b)&&opposite.has(c*310+d));
  assert(enumeration.length===unique.size&&enumeration.every(q=>unique.has(q.join(","))),"independent graph enumeration");
  const used=new Set(),output=[];
  for(const [count,expected,perimeters,nodes,limited,profileNodes]of record.classes){
    const ids=surviving[count],closure=groups[count],rows=closure.flatMap(b=>b.rows);
    assert(ids.length===expected&&same(rows.map(x=>x.ordinal),ids),"retained row coverage "+count);
    assert(closure.every(b=>!b.answer),"coordinate result "+count);
    for(const id of ids){const q=frames[id],edge=new Set(q.flatMap(k=>envelopes[k].map(c=>c>>1)));
      assert(labels.length-edge.size===count&&!used.has(id),"interior tile count or duplicate");used.add(id);}
    const sum=k=>rows.reduce((s,row)=>s+(row[k]||0),0);
    assert(sum("valid")===perimeters&&sum("nodes")===nodes&&sum("limits")===limited&&sum("projectionNodes")===profileNodes,"terminal census "+count);
    const unfinished=closure.flatMap(b=>b.open),replay=deeper[count]||[];
    assert(unfinished.length===limited&&same(unfinished,replay.map(r=>r.slice(0,3))),"all capped IDs replayed "+count);
    assert(replay.every(r=>r[3]==="exhausted"),"deep search completeness");
    output.push([count,expected,perimeters,nodes,limited,replay.reduce((sum,r)=>sum+r[4],0)]);
  }
  assert(used.size===14036,"aggregate frame count");
  return{rawBoundaries:Number(weights[side]),frames:frames.length,verifiedTerminalCounts:output};
}
const raw=Buffer.from(text("frame-ordinals.b64"),"base64"),frames=[];
if(raw.length%5)throw Error("bad frame encoding");
for(let p=0;p<raw.length;p+=5)frames.push(Array.from({length:4},(_,j)=>raw[p+j]+256*((raw[p+4]>>j)&1)));

const groups={17:[json("interior17-independent.json")],18:[],19:[],20:[]};
for(const [m,count]of [[18,3753],[19,8945]])for(let i=0;i<count;i+=500)groups[m].push(...json("interior"+m+"-"+i+"-"+Math.min(i+500,count)+".json"));
const raw20=json("interior20-complete.json");
groups[20]=raw20.first;
const result=verifyTerminal(json("complete-34.json"),json("roots-310.json"),frames,json("retained-frame-ordinals.json"),groups,{19:json("interior19-deep.json").results,20:raw20.final.results});
console.log(JSON.stringify(result,null,2));
