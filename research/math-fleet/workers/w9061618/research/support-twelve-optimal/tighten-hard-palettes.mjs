import {readFileSync, writeFileSync, mkdirSync} from 'node:fs';
import {join} from 'node:path';

function physicalRows(large) {
  const rows=large.slice();
  for(let i=0;i<13;i++) for(let j=0;j<i;j++) {
    const edge=2**i+2**j;
    if(!large.some(mask=>(mask&edge)===edge)) rows.push(edge);
  }
  return rows;
}
function pop(mask) {let n=0;while(mask){mask&=mask-1;n++;}return n;}
function sites(mask) {const out=[];for(let i=0;i<13;i++)if(mask&(1<<i))out.push(i);return out;}
function check(rows,colors,limit) {
  if(colors.length!==rows.length)return false;
  const places=new Uint16Array(limit);
  for(let i=0;i<rows.length;i++){
    const color=colors[i];
    if(color<0||color>=limit||places[color]&rows[i])return false;
    places[color]|=rows[i];
  }
  return true;
}
function unpack(code,n) {let c=BigInt(code);const res=[];for(let i=0;i<n;i++){res.push(Number(c&15n));c>>=4n;}if(c!==0n)throw Error('unused color digits');return res;}
function pack(colors) {let n=0n;for(let i=colors.length-1;i>=0;i--)n=(n<<4n)+BigInt(colors[i]);return n.toString();}
function tighten(rows,cap=1000000) {
  const sitesAt=rows.map(sites),incident=Array.from({length:13},()=>[]);
  const neighbors=rows.map((m,i)=>rows.map((t,j)=>i!==j&&(m&t)?j:-1).filter(j=>j>=0));
  const assigned=new Int8Array(rows.length).fill(-1), used=new Uint16Array(13);
  for(let i=0;i<rows.length;i++){
    for(const v of sitesAt[i])incident[v].push(i);
    if(rows[i]&4096){
      if(sitesAt[i].length!==2)throw Error('large line through distinguished hole');
      const c=sitesAt[i][0]; assigned[i]=c;
      for(const v of sitesAt[i])used[v]|=1<<c;
    }
  }
  if(used[12]!==4095)throw Error('not twelve spokes');
  let nodes=0;
  function solve(){
    if(++nodes>cap)throw Error('search limit');
    const domains=new Uint16Array(rows.length);let best=-1,min=13,most=-1;
    for(let i=0;i<rows.length;i++)if(assigned[i]<0){
      let blocked=0;for(const v of sitesAt[i])blocked|=used[v];
      const domain=4095 & ~blocked, n=pop(domain);
      if(!n)return false;
      domains[i]=domain;
      const degree=neighbors[i].reduce((s,j)=>s+Number(assigned[j]<0),0);
      if(n<min||(n===min&&degree>most)){best=i;min=n;most=degree;}
    }
    if(best<0)return true;
    if(min<5){
      for(const ids of incident){
        const open=ids.filter(i=>assigned[i]<0);
        if(open.length<2)continue;
        open.sort((a,b)=>pop(domains[a])-pop(domains[b]));
        const match=new Int16Array(12).fill(-1);
        function extend(i,seen){
          for(let mask=domains[i];mask;mask&=mask-1){
            const b=mask&-mask,c=31-Math.clz32(b);if(seen[c])continue;seen[c]=1;
            if(match[c]<0||extend(match[c],seen)){match[c]=i;return true;}
          }
          return false;
        }
        for(const i of open)if(!extend(i,new Uint8Array(12)))return false;
      }
    }
    const order=[];
    for(let mask=domains[best];mask;mask&=mask-1){
      const bit=mask&-mask;let cost=0;
      for(const j of neighbors[best])if(domains[j]&bit)cost+=4096>>pop(domains[j]);
      order.push([cost,31-Math.clz32(bit)]);
    }
    order.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    for(const [,c] of order){
      const bit=1<<c;assigned[best]=c;
      for(const v of sitesAt[best])used[v]|=bit;
      if(solve())return true;
      for(const v of sitesAt[best])used[v]^=bit;
      assigned[best]=-1;
    }
    return false;
  }
  if(!solve())return {colors:null,nodes};
  return {colors:Array.from(assigned),nodes};
}
function recolorRank(originalModels,originalCodes) {
  const models=originalModels.trim().split(/\r?\n/).map(s=>s.split(/\s+/).map(Number));
  const codes=originalCodes.trim().split(/\r?\n/);
  if(codes.length!==models.length)throw Error('bank length');
  const changes=[],allCodes=[];let cells=0,kept=0,relabelled=0,nodes=0,maxNodes=0;
  for(let i=0;i<models.length;i++){
    const [ix,old]=codes[i].split(/\s+/);
    if(Number(ix)!==i)throw Error('original index');
    const rows=physicalRows(models[i]),colors=unpack(old,rows.length);
    if(!check(rows,colors,13))throw Error('original bank failed');
    const palette=Array.from(new Set(colors)).sort((a,b)=>a-b);let replacement;
    if(palette.length===13){
      const next=tighten(rows);
      if(!next.colors)throw Error('12 colors infeasible: '+i);
      replacement=next.colors;nodes+=next.nodes;maxNodes=Math.max(maxNodes,next.nodes);
      changes.push([i,pack(replacement)]);
    }else if(Math.max(...colors)>11){
      replacement=colors.map(c=>palette.indexOf(c));relabelled++;
    }else{replacement=colors;kept++;}
    if(!check(rows,replacement,12))throw Error('recolored bank failed at '+i);
    cells+=rows.length;
    allCodes.push(i+' '+pack(replacement));
  }
  return {summary:{models:models.length,cells,recomputed:changes.length,kept,relabelled,nodes,maxNodes},
    changes,allCodes:allCodes.join('\n')+'\n'};
}

const [modelFile, oldCodeFile, destination] = process.argv.slice(2);
if (!destination) throw new Error("expected models.txt, original codes.txt and output directory");
const result = recolorRank(readFileSync(modelFile,'utf8'), readFileSync(oldCodeFile,'utf8'));
mkdirSync(destination,{recursive:true});
writeFileSync(join(destination,'codes-12.txt'),result.allCodes);
writeFileSync(join(destination,'changed-codes.txt'),result.changes.map(([i,c])=>i+' '+c).join('\n')+'\n');
writeFileSync(join(destination,'summary.json'),JSON.stringify(result.summary,null,2)+'\n');
console.log(JSON.stringify(result.summary));
