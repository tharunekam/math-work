function oddLayouts(j,which){const cells=[];for(let i=1;i<2*j;i++)if(i!==j)cells.push([-i,i,2*i]);const special=which?[[2*j-1,j,j],[2*j,j+1,j],[4*j-1,2*j-1,2*j]]:[[2*j-1,j-1,j],[2*j,j,j],[4*j-1,2*j,2*j]];return {cells,special:special.filter(v=>v[1])};}
function classifyOdd(j,sky,atlas,{perBoard=2000000,limit=5000000}={}){
 if(j<1||j>16)throw Error("index outside finite atlas");
 const p=oddLayouts(j,0),q=oddLayouts(j,1),cells=p.cells,n=cells.length;if(n>26)throw Error("too many ordinary labels");
 const area=k=>k[1]*k[2],weights=cells.map(area),T=(16*j**3-j)/3,labels=cells.map(z=>-z[0]),full=2**n-1;
 const stats={T,candidateSpecial:0,ordinarySets:0,partitions:0,boards:0,nodes:0,limits:0,open:0},records=[],memo=new Map();
 if(j%4===2||j%4===3)return {j,modFour:true,stats,records};
 const root=new Int16Array(T+1);for(let s=1;s*s<=T;s++)root[s*s]=s;
 const atlasMasks=new Set(atlas.map(h=>BigInt("0x"+h))),known=new Set();
 for(const m of atlasMasks){let mask=0,original=0n;for(let i=0;i<n;i++)if(m&(1n<<BigInt(labels[i]-1))){mask|=1<<i;original|=1n<<BigInt(labels[i]-1);}if(original===m)known.add(mask);}
 const specialArea=p.special.reduce((x,v)=>x+area(v),0),specialMax=2*j,ordinary=[],special=[];
 let sum=0,count=0,last=0;
 for(let t=0;t<=full;t++){const m=t^(t>>>1);if(t){const bit=m^last,i=31-Math.clz32(bit),s=m&bit?1:-1;sum+=s*weights[i];count+=s;}last=m;
  const s=root[sum],ss=root[sum+specialArea],lg=m?labels[31-Math.clz32(m)]*2:0;
  if(s&&s>=lg&&count>=9&&(count>10||known.has(m))) {if(!ordinary[s])ordinary[s]=[];ordinary[s].push(m);stats.ordinarySets++;}
  if(ss>=specialMax&&ss>=lg&&n-count>=9){special.push([m,ss,sum+specialArea,count]);stats.candidateSpecial++;}
 }
 const fullPairsByArea=new Map();
 function sides(total){if(!fullPairsByArea.has(total)){const ps=[];for(let s=2;2*s*s<=total;s+=2){const t=root[total-s*s];if(t&&ordinary[s]&&ordinary[t])ps.push([s,t]);}fullPairsByArea.set(total,ps);}return fullPairsByArea.get(total);}
 function check(m,s,kind){
  const key=m+"|"+kind;if(memo.has(key))return memo.get(key);
  if(!kind&&known.has(m)){memo.set(key,true);return true;}
  const parts=cells.filter((v,i)=>m&(1<<i));if(kind)parts.push(...(kind===1?p.special:q.special));
  parts.sort((a,b)=>area(b)-area(a)||a[0]-b[0]);const z=sky(parts,s,{budget:perBoard,cache:30000});stats.boards++;stats.nodes+=z.nodes;if(z.capped)stats.limits++;
  const out=z.capped?"unknown":z.solution?z.solution:false;memo.set(key,out);return out;
 }
 function assess(m,s,normals){stats.partitions++;const small=[[m,s,1],[m,s,2],...normals.map(([x,y])=>[x,y,0])].sort((a,b)=>pop(a[0])+(a[2]?3:0)-pop(b[0])-(b[2]?3:0));const done=[];for(const [h,w,f]of small){let r=check(h,w,f);if(!r)return;done.push({mask:h,side:w,kind:f,answer:r});}stats.open++;records.push(done);}
 function pop(m){let z=0;for(;m;m&=m-1)z++;return z;}
 for(const [m,s,A,k]of special){const remainder=full^m,res=T-A,d=root[res],rc=n-k,heavy=labels[31-Math.clz32(remainder)]*2;
  if(d&&d>=heavy&&(rc>10||known.has(remainder)))assess(m,s,[[remainder,d]]);
  if(rc<18)continue;for(const [a,b]of sides(res)){
   const list=ordinary[a].length<ordinary[b].length?ordinary[a]:ordinary[b],z=list===ordinary[a]?a:b,other=z===a?b:a;
   for(const h of list){if(h&m)continue;const l=remainder^h;if(!l||(a===b&&l<h))continue;const cnt=pop(l);if(cnt<9||(cnt<=10&&!known.has(l)))continue;
    if(2*labels[31-Math.clz32(l)]>other)continue;assess(m,s,[[h,z],[l,other]]);
   }
  }
  if(stats.partitions>limit)throw Error("partition budget");
 }
 return {j,modFour:false,stats,records};
}
function solveGroupedProfile(parts,side,options={}){
 const n=parts.length,full=2**n-1,N=side,sky=new Uint16Array(N),orient=parts.map(([k,a,b])=>[[a,b],[b,a]]);
 const sum=parts.reduce((q,[,a,b])=>q+a*b,0);if(sum!==N*N||n>28)throw Error("area/piece limit");
 const boundary=new Map(), fullEdge=(1n<<BigInt(N+1))-1n;
 function edge(mask){if(!mask)return 1n;if(boundary.has(mask))return boundary.get(mask);const bit=mask&-mask,i=31-Math.clz32(bit),p=edge(mask^bit);
  const [a,b]=orient[i][0];const v=(p|(p<<BigInt(a))|(p<<BigInt(b)))&fullEdge;boundary.set(mask,v);return v;
 }
 const seen=new Set(),stack=[],odd=[],stat={nodes:0,edges:0,projections:0,cacheHits:0,capped:false},budget=options.budget??1000000;
 const maxCache=options.cache??90000,shape=options.projection;
 function visit(mask){
  if(!mask)return stack.map(p=>p.slice());if(++stat.nodes>budget){stat.capped=true;return null;}
  const e=edge(mask),valleys=[];let minimum=N;
  for(let i=0;i<N;){let j=i+1;const y=sky[i];while(j<N&&sky[j]===y)j++;minimum=Math.min(minimum,y);if(y<N&&(i===0||sky[i-1]>y)&&(j===N||sky[j]>y)){
    if(!((e>>BigInt(j-i))&1n)){stat.edges++;return null;}
    valleys.push([i,y,j-i]);}i=j;}
  for(let m=mask;m;m&=m-1){const i=31-Math.clz32(m&-m);if(Math.min(...orient[i][0])>N-minimum)return null;}
  let moves=null;
  for(const [x,y,width]of valleys){let cand=[];
    for(let m=mask;m;m&=m-1){const bit=m&-m,i=31-Math.clz32(bit),[k]=parts[i];for(const [a,b]of orient[i]){
     if(a>width||y+b>N||(!stack.length&&a<b))continue;
     if(stack.length&&i<stack[0][5]&&(x===0||x+a===N)&&(y===0||y+b===N))continue;
     if(!((edge(mask^bit)>>BigInt(width-a))&1n))continue;
     const pt=a%2?[b/2,0,y]:b%2?[a/2,1,x]:null;
     if(pt&&shape&&!shape([...odd,pt])){stat.projections++;continue;}
     cand.push([k,x,y,a,b,i,pt]);}}
   if(!cand.length)return null;if(!moves||cand.length<moves.length)moves=cand;
  }
  if(!moves)throw Error("no valley");const key=mask+"|"+(stack[0]?.[5]??0)+"|"+String.fromCharCode(...sky);
  if(seen.has(key)){stat.cacheHits++;return null;}
  for(const move of moves){const [k,x,y,a,b,i,pt]=move;sky.fill(y+b,x,x+a);stack.push(move);if(pt)odd.push(pt);
    const res=visit(mask^(1<<i));if(pt)odd.pop();stack.pop();sky.fill(y,x,x+a);
    if(res||stat.capped)return res;}
  if(seen.size<maxCache)seen.add(key);return null;
 }
 const result=visit(full);return {...stat,solution:result?.map(v=>v.slice(0,5))??null};
}


const {readFileSync}=await import("node:fs");
const atlasJSON=JSON.parse(readFileSync(new URL("../n51-diagonal/consecutive-domino-prefixes-through-34.json",import.meta.url),"utf8"));
const atlas=atlasJSON.stdout.split("\n").filter(row=>row.startsWith("square ")).map(row=>row.split(" ")[1]);
if(atlas.length!==6)throw Error("expected six original small-square inventories");
const end=Number(process.argv[2]??12);
if(!Number.isSafeInteger(end)||end<1||end>14)throw Error("supported upper bound is 1–14");
for(let j=1;j<=end;j++)console.log(JSON.stringify(classifyOdd(j,solveGroupedProfile,atlas,{perBoard:2400000})));
