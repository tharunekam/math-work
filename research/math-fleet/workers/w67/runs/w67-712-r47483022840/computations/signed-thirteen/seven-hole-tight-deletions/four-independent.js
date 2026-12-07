function independentNine(ordinary,h){
 const pop=x=>{let k=0;while(x){x&=x-1;k++;}return k;};
 const T=Array.from({length:512},(_,i)=>i).filter(i=>pop(i)===3),old=new Set(ordinary);
 const domain=Array.from({length:9},(_,i)=>Array.from({length:512},(_,m)=>m).filter(m=>!(m>>i&1)&&ordinary.every(t=>!(t>>i&1)||((t&~(1<<i))&m)!==(t&~(1<<i)))).map(m=>[m,pop(m)*(pop(m)-1)/2]).sort((a,b)=>b[1]-a[1]));
 const order=Array.from({length:9},(_,i)=>i).sort((a,b)=>domain[a].length-domain[b].length||b-a);
 const rows=Array(9).fill(0),result=[];let nodes=0,target=84-ordinary.length-h,orientations=0;
 function visit(k,total){
  nodes++;if(total>target)return;
  const f=[];let ceiling=0;
  for(let o=k;o<9;o++){const i=order[o];let forbidden=0;for(let p=0;p<k;p++)if(rows[order[p]]>>i&1)forbidden|=1<<order[p];f.push(forbidden);ceiling+=domain[i].find(([m])=>!(m&forbidden))[1];}
  if(total+ceiling<target)return;
  if(k===9){
   if(total!==target)return;
   orientations++;
   const holes=T.filter(t=>!old.has(t)&&!order.some(i=>(t>>i&1)&&((t^(1<<i))&rows[i])===(t^(1<<i))));
   if(holes.length!==h)throw Error("fork/ordinary partition");
   const D=order.slice().sort((a,b)=>a-b).map(i=>ordinary.filter(t=>t>>i&1).length-2*holes.filter(t=>t>>i&1).length);
   if(D.filter(r=>r===15).length>=2)result.push({rows:rows.slice(),D,holes});
   return;
  }
  const i=order[k];for(const [m,F]of domain[i])if(!(m&f[0])){rows[i]=m;visit(k+1,total+F);}
 }
 visit(0,0);return {result,nodes,orientations};
}
function independentLinks(ordinary,P,rootIsLeaf,newHoleCount){
 const {D,rows,holes}=P,oldHoleCount=holes.length,pairs=[],table=new Map();
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const p=(1<<i)|(1<<j);table.set(p,pairs.length);pairs.push([i,j,p]);}
 const triplePairs=ordinary.map(t=>pairs.flatMap(([i,j,p],k)=>(p&t)===p?[k]:[]));
 const targets=D.map(t=>{const out=new Set();for(let high=1;high<=3;high++)for(let graph=0;graph<64;graph++){
 let edges=0,deg=0;for(let bit=0;bit<6;bit++)if(graph>>bit&1){edges++;if(bit<3)deg++;}
 if(high===3&&graph!==63)continue;
 if(t===18-3*high+edges)out.add(high+","+(4+high-deg));
 }return out;});
 const vOrd=Array(36).fill(false),newE=(rootIsLeaf?66:64)+2*(oldHoleCount+newHoleCount)-ordinary.length;
 const answer=[],stats={io:0,fork:0,k4:0};
 const parentAdj=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>!!(rows[i]>>j&1)));
 for(let code=0;code<19683;code++){stats.io++;let val=code,out=0,inc=0;for(let i=0;i<9;i++){const trit=val%3;val=Math.floor(val/3);if(trit===1)out|=1<<i;if(trit===2)inc|=1<<i;}
 let count=0;for(let p=0;p<36;p++){const [i,j,mask]=pairs[p];vOrd[p]=(out&mask)!==mask&&!(inc>>i&1&&parentAdj[i][j])&&!(inc>>j&1&&parentAdj[j][i]);count+=vOrd[p];}
 if(count!==newE+newHoleCount)continue;stats.fork++;
 const conflicts=triplePairs.filter(fs=>fs.every(p=>vOrd[p]));
 for(let repair=-1;repair<36;repair++){if(newHoleCount===0&&repair!==-1||newHoleCount===1&&(repair<0||!vOrd[repair]))continue;
 if(conflicts.some(t=>!t.includes(repair)))continue;stats.k4++;
 const vertex=Array(9).fill(0);const local=[];
 for(let p=0;p<36;p++)if(vOrd[p]){const [i,j,m]=pairs[p],w=p===repair?-2:1;vertex[i]+=w;vertex[j]+=w;if(p!==repair)local.push(m);}
 let possible=new Set([0]);
 for(let i=0;i<9;i++){const next=new Set();for(const x of possible)for(let a=1;a<=3;a++)if(targets[i].has(a+","+vertex[i]))next.add(a+x);possible=next;if(!next.size)break;}
 if(!possible.has(20))continue;
 answer.push({incoming:inc,outgoing:out,local,holes:repair<0?[]:[pairs[repair][2]]});
 }}
 return {answer,stats};
}
function independentTriple(c,a,b){
 const parents=[c,a,b],both=[1,1,3],oldPairs=[[0,1],[0,2],[1,2]],all=511;
 for(let flags=0;flags<27;flags++){
 const out=[0,0,0],inpair=[];let k=flags;for(const [i,j]of oldPairs){const q=k%3;k=Math.floor(k/3);if(q===1)out[i]|=1<<j;if(q===2)out[j]|=1<<i;}
 if(out.some(t=>t&&(t&(t-1))))continue;
 let compatible=true;
 for(let z=0;z<3;z++){const [i,j]=oldPairs[z];let count=0,ordinary=0;
 for(let v=0;v<9;v++){
  const fork=Boolean((parents[i].incoming>>v&1)&&(parents[j].incoming>>v&1))||Boolean((out[i]>>j&1)&&(parents[i].outgoing>>v&1))||Boolean((out[j]>>i&1)&&(parents[j].outgoing>>v&1));
  if(fork)count++;else ordinary|=1<<v;
 }
 if(count!==both[z]||parents[i].local.some(t=>(t&ordinary)===t&&parents[j].local.includes(t))){compatible=false;break;}
 }
 if(compatible)return true;
 }
 return false;
}
function replay(e48,e50){
const result=[];
for(const [h,systems]of [[0,e48],[1,e50]]){
 const stats={h,parents:0,dirNodes:0,orientation:0,selected:0,choices:0,fork:0,k4:0,leaf:0,centre:0,centreSpecial:0,tripleTries:0,compatible:0};
 for(const ordinary of systems){const checks=independentNine(ordinary,h);
 stats.parents++;stats.dirNodes+=checks.nodes;stats.orientation+=checks.orientations;stats.selected+=checks.result.length;
 for(const P of checks.result){const opts={};
 for(const [type,leaf,add]of [["leaf",true,1],["centre",false,0],...h?[]:[["centreSpecial",false,1]]]){
 const {answer,stats:S}=independentLinks(ordinary,P,leaf,add);opts[type]=answer;stats.choices+=S.io;stats.fork+=S.fork;stats.k4+=S.k4;stats[type]+=answer.length;
 }
 for(const c of [...opts.centre,...opts.centreSpecial||[]])for(const a of opts.leaf)for(const b of opts.leaf){stats.tripleTries++;if(independentTriple(c,a,b))stats.compatible++;}
 }}if(stats.compatible)throw Error("unexcluded tight pattern");result.push(stats);
}return result;
}

const read=require("node:fs").readFileSync;const path=require("node:path");
const get=f=>JSON.parse(read(path.join(__dirname,f),"utf8"));console.log(JSON.stringify(replay(get("E48-H0.json"),get("E50-H1.json")),null,2));
