function straightFrames(S,L,B,A,ordinals,minHeight,profile) {
 const cases=new Map(),stats={frames:0,oriented:0,pairedOrders:0,breaks:0,highBreaks:0,areaReject:0,duplicate:0},bc=c=>1n<<BigInt(c>>1),mask=cs=>cs.reduce((m,c)=>m|bc(c),0n),energy=cs=>[...new Set(cs.map(c=>c>>1))].reduce((t,i)=>t+L[i]*(L[i]+1),0);
 const all=(1n<<BigInt(L.length))-1n,sums=new Map(),signatures=[];
 for(const ordinal of ordinals){stats.frames++;const Q=A[ordinal];for(const axis of[0,1]){stats.oriented++;const [l,r,b,t]=axis?[Q[2],Q[3],Q[0],Q[1]]:Q,rr=profile(S,L,B,Q,axis,100000,100000);if(rr.total!==rr.tested||rr.kept.length!==rr.matched)throw Error('partial wall perm');
   let used=mask(Q.flatMap(i=>B[i])),inner=all^used,raw=inner.toString();if(!sums.has(raw)){let d=1n;const list=[];for(let i=0;i<L.length;i++)if(inner>>BigInt(i)&1n){let a=L[i]*(L[i]+1);d|=d<<BigInt(a/2);list.push(i);}sums.set(raw,[d,list]);}
   const [spectrum,labels]=sums.get(raw);
   for(const [left,right]of rr.kept){stats.pairedOrders++;const first=new Map();let hh=0;for(let j=0;j<left.length-1;j++){let c=left[j];hh+=L[c>>1]+1-c%2;first.set(hh,j+1);}hh=0;for(let j=0;j<right.length-1;j++){let c=right[j];hh+=L[c>>1]+1-c%2;if(!first.has(hh))continue;stats.breaks++;let small=Math.min(hh,S-hh);if(small<minHeight)continue;stats.highBreaks++;
    const at=first.get(hh),low=[left.slice(0,at),right.slice(0,j+1),B[b]],high=[left.slice(at).reverse(),right.slice(j+1).reverse(),B[t]],smallPlan=hh<=S/2?low:high,largePlan=hh<=S/2?high:low;
    const required=energy(smallPlan.flat()),remaining=S*small-required;if(remaining<0||remaining%2||!(spectrum>>BigInt(remaining/2)&1n)){stats.areaReject++;continue;}
    const name=small+':'+JSON.stringify(smallPlan)+'|'+raw+'|'+JSON.stringify(largePlan);if(cases.has(name)){stats.duplicate++;continue;}
    cases.set(name,{ordinal,axis,height:small,small:smallPlan,large:largePlan,inner:labels,remaining});
   }}}
 }
 return {stats,cases:[...cases.values()]};
}
function regionGate(W,H,placed,L,ids){
 const xs=[...new Set([0,W,...placed.flatMap(q=>[q[1],q[1]+q[3]])])].sort((a,b)=>a-b),ys=[...new Set([0,H,...placed.flatMap(q=>[q[2],q[2]+q[4]])])].sort((a,b)=>a-b),X=xs.length-1,Y=ys.length-1,g=new Uint8Array(X*Y);
 for(const[,x,y,w,h]of placed){const a=xs.indexOf(x),r=xs.indexOf(x+w);for(let j=ys.indexOf(y);j<ys.indexOf(y+h);j++)g.fill(1,j*X+a,j*X+r);}
 let spans=0n;for(const horizontal of[true,false]){const nx=horizontal?X:Y,ny=horizontal?Y:X,line=horizontal?xs:ys;for(let j=0;j<ny;j++){let start=-1;for(let i=0;i<=nx;i++){const used=i===nx||g[horizontal?j*X+i:i*X+j];if(!used&&start<0)start=i;if(used&&start>=0){spans|=1n<<BigInt(line[i]-line[start]);start=-1;}}}}
 const clauses=new Set();function fits(x,y,w,h){return x>=0&&y>=0&&x+w<=W&&y+h<=H&&!placed.some(([,a,b,c,d])=>x<a+c&&a<x+w&&y<b+d&&b<y+h);}
 for(let j=0;j<Y;j++)for(let i=0;i<X;i++)if(!g[j*X+i])for(const dx of[1,-1]){if(dx===1?(i&&!g[j*X+i-1]):(i+1<X&&!g[j*X+i+1]))continue;for(const dy of[1,-1]){if(dy===1?(j&&!g[(j-1)*X+i]):(j+1<Y&&!g[(j+1)*X+i]))continue;
  const x=xs[i+Number(dx<0)],y=ys[j+Number(dy<0)];let mask=0;for(const[h,i]of ids.entries()){const k=L[i];for(const w of[k,k+1]){const n=2*k+1-w;if(fits(dx>0?x:x-w,dy>0?y:y-n,w,n)){mask|=1<<h;break;}}}clauses.add(mask);}}
 return {spans,clauses:[...clauses]};}
function threeSides(W,H,L,plan){const [lc,rc,oc]=plan,starts=[],seen=new Map();
 function append(row,m){const[k,x,y,w,h]=row;if(x<0||x+w>W||y<0||y+h>H)return false;const old=m.get(k);if(old)return old.every((z,j)=>z===row[j]);for(const [K,X,Y,U,V]of m.values())if(x<X+U&&X<x+w&&y<Y+V&&Y<y+h)return false;m.set(k,row);return true;}
 for(const[s,cs]of[lc,rc].entries()){let p=0;for(const c of cs){const k=L[c>>1],w=k+c%2,h=2*k+1-w;if(!append([k,s?W-w:0,p,w,h],seen))return [];p+=h;}if(p!==H)throw Error('wall height');}
 const l=oc.find(c=>(c>>1)===(lc[0]>>1)),r=oc.find(c=>(c>>1)===(rc[0]>>1)),mid=oc.filter(c=>c!==l&&c!==r);if(l===undefined||r===undefined||l===r)return [];
 function perm(i){if(i<mid.length){for(let j=i;j<mid.length;j++){[mid[i],mid[j]]=[mid[j],mid[i]];perm(i+1);[mid[i],mid[j]]=[mid[j],mid[i]];}return;}
 const m=new Map(seen);let x=0;for(const c of [l,...mid,r]){const k=L[c>>1],h=k+c%2,w=2*k+1-h;if(!append([k,x,0,w,h],m))return;x+=w;}if(x!==W)throw Error('wall width');starts.push([...m.values()]);}
 perm(0);return starts;}
function inventoryCandidates(L,indices,area){const half=indices.length>>1;function part(ids){let rows=[[0,0]];for(const [j,i]of ids.entries()){let k=L[i],a=k*(k+1);for(let t=rows.length-1;t>=0;t--){const [sum,m]=rows[t];if(sum+a<=area)rows.push([sum+a,m|1<<j]);}}return rows;}
 const l=indices.slice(0,half),r=indices.slice(half),suffix=new Map();for(const [sum,m]of part(r)){if(!suffix.has(sum))suffix.set(sum,[]);suffix.get(sum).push(m);}let all=[];for(const [s,ml]of part(l))for(const mr of suffix.get(area-s)||[]){let mt=ml|mr<<half;all.push(mt);}return all;}
function realizeStraight(S,L,plans,solver,cap){const cached=new Map();const out={rescue:0,otherTrials:0,otherNodes:0,foundLarge:[],cached:0,gated:0,cases:plans.length,placements:0,areaSelections:0,trials:0,nodes:0,caps:[],smallPositive:[],largeTrials:0,largeNodes:0,largeCaps:[],answer:null};
 for(const [i,v] of plans.entries()){const corners=threeSides(S,v.height,L,v.small);out.placements+=corners.length;if(!corners.length)continue;const potential=inventoryCandidates(L,v.inner,v.remaining);out.areaSelections+=potential.length;const pots=new Map();for(const [j,initial]of corners.entries()){const geo=regionGate(S,v.height,initial,L,v.inner),id=initial.map(t=>t.join(',')).sort().join(':');for(const m of potential){if(geo.clauses.some(x=>!(x&m))){out.gated++;continue;}let pool=v.inner.filter((x,t)=>m>>t&1).map(x=>L[x]);let span=pots.get(m);if(span===undefined){span=1n;for(const k of pool)span|=span<<BigInt(k)|span<<BigInt(k+1);pots.set(m,span);}if(geo.spans&~span){out.gated++;continue;}const tag=v.height+'|'+id+'|'+pool.join(',');let p=cached.get(tag);if(!p){p=solver(S,v.height,initial,pool,cap);out.nodes+=p.nodes;out.trials++;if(cached.size>40000)cached.clear();cached.set(tag,p);}else out.cached++;if(p.limit){let unknown=false,answer=null;const rest=v.inner.filter((x,t)=>!(m>>t&1)).map(x=>L[x]);for(const large of threeSides(S,S-v.height,L,v.large)){const q=solver(S,S-v.height,large,rest,cap);out.otherTrials++;out.otherNodes+=q.nodes;if(q.answer){answer=q.answer;break;}unknown||=q.limit;}
 if(answer){out.foundLarge.push({i,j,m,tiles:answer});const again=solver(S,v.height,initial,pool,cap*12);out.nodes+=again.nodes;if(again.answer){out.answer=[...again.answer,...answer.map(([k,x,y,w,h])=>[k,x,S-y-h,w,h])];return out;}if(again.limit)out.caps.push([i,j,m]);else out.rescue++;}
 else if(unknown)out.caps.push([i,j,m]);else out.rescue++;continue;}if(!p.answer)continue;
   out.smallPositive.push({index:i,order:j,subset:m,height:v.height,tiles:p.answer});for(const big of threeSides(S,S-v.height,L,v.large)){const rest=v.inner.filter((x,t)=>!(m>>t&1)).map(x=>L[x]),q=solver(S,S-v.height,big,rest,cap);out.largeNodes+=q.nodes;out.largeTrials++;if(q.limit)out.largeCaps.push([i,j,m]);if(q.answer){out.answer=[...p.answer,...q.answer.map(([k,x,y,w,h])=>[k,x,S-y-h,w,h])];return out;}}}}}
 return out;}
function rectangleCompletion(width,height,initial,inventory,cap=2000,allowed=null) {
 const pos=initial.map(t=>t.slice()),pool=inventory.slice().sort((a,b)=>b-a),out={nodes:0,parity:0,strip:0,capacity:0,corner:0,limit:false,answer:null};
 function check(){if(out.nodes>=cap){out.limit=true;return;}out.nodes++;if(!pool.length){out.answer=pos.map(t=>t.slice());return;}
  let Xcharge=-(width%2)*height,Ycharge=-(height%2)*width;for(const[k,x,y,w,h] of pos){if(w%2)Xcharge+=(x%2?-h:h);if(h%2)Ycharge+=(y%2?-w:w);}
  let signed=1n,weight=0,edges=1n;for(const k of pool){const e=k+(k%2);weight+=e;signed|=signed<<BigInt(e);edges|=(edges<<BigInt(k))|(edges<<BigInt(k+1));}
  function attainable(v){const d=weight+v;return d>=0&&d%2===0&&!!(signed>>BigInt(d/2)&1n);}
  if(!attainable(-Xcharge-Ycharge)||!attainable(-Xcharge+Ycharge)){out.parity++;return;}
  const xs=[...new Set([0,width,...pos.flatMap(q=>[q[1],q[1]+q[3]])])].sort((a,b)=>a-b),ys=[...new Set([0,height,...pos.flatMap(q=>[q[2],q[2]+q[4]])])].sort((a,b)=>a-b);
  const W=xs.length-1,H=ys.length-1,grid=new Uint8Array(W*H);for(const[,x,y,w,h]of pos){const a=xs.indexOf(x),b=xs.indexOf(x+w),c=ys.indexOf(y),d=ys.indexOf(y+h);for(let j=c;j<d;j++)grid.fill(1,j*W+a,j*W+b);}
  function axis(horizontal){const Nx=horizontal?W:H,Ny=horizontal?H:W,X=horizontal?xs:ys,Y=horizontal?ys:xs,spaces=new Int32Array((horizontal?width:height)+1);
   for(let j=0;j<Ny;j++){let open=-1;for(let i=0;i<=Nx;i++){const used=i===Nx||grid[horizontal?j*W+i:i*W+j];if(!used&&open<0)open=i;if(used&&open>=0){const d=X[i]-X[open];if(!(edges>>BigInt(d)&1n)){out.strip++;return false;}spaces[d]+=d*(Y[j+1]-Y[j]);open=-1;}}}
   let cells=0,needed=0,prev=(horizontal?width:height)+1;for(const k of pool){for(let d=prev-1;d>=k;d--)cells+=spaces[d];needed+=k*(k+1);if(needed>cells){out.capacity++;return false;}prev=k;}return true;}
  if(!axis(true)||!axis(false))return;
  let choices=null;for(let j=0;j<H;j++)for(let i=0;i<W;i++)if(!grid[j*W+i])for(const dx of [1,-1]){
   if(dx===1?(i&& !grid[j*W+i-1]):(i+1<W&&!grid[j*W+i+1]))continue;
   for(const dy of [1,-1]){if(dy===1?(j&&!grid[(j-1)*W+i]):(j+1<H&&!grid[(j+1)*W+i]))continue;
    const px=xs[i+(dx===-1)],py=ys[j+(dy===-1)],moves=[];let beaten=false;
    for(let idx=0;idx<pool.length;idx++){const k=pool[idx];for(const w of [k,k+1]){const h=2*k+1-w,x=dx===1?px:px-w,y=dy===1?py:py-h;
     if(x<0||y<0||x+w>width||y+h>height)continue;if(allowed&&!allowed(k,x,y,w,h))continue;if(pos.some(([,X,Y,A,B])=>x<X+A&&X<x+w&&y<Y+B&&Y<y+h))continue;
     moves.push([idx,[k,x,y,w,h]]);if(choices&&moves.length>=choices.length){beaten=true;break;}}if(beaten)break;}
    if(beaten)continue;if(!moves.length){out.corner++;return;}choices=moves;
   }}
  if(!choices)throw Error('empty corner domain');for(const[idx,box]of choices){const k=pool[idx];pool.splice(idx,1);pos.push(box);check();pos.pop();pool.splice(idx,0,k);if(out.limit||out.answer)return;}
 }
 const keys=new Set(pos.map(t=>t[0]).concat(pool));if(keys.size!==pos.length+pool.length||[...keys].reduce((s,k)=>s+k*(k+1),0)!==width*height)throw Error("inventory area");check();return out;
}


function axisProfiles(S,labels,roots,quad,axis,cap=10000,save=12) {
 const [A,B,C,D]=axis?[quad[2],quad[3],quad[0],quad[1]]:quad,na=c=>labels[c>>1]+(c%2),ta=c=>2*labels[c>>1]+1-na(c);
 const on=(r,i)=>roots[r].some(c=>c>>1===i),common=(a,b)=>roots[a].find(c=>on(b,c>>1))>>1;
 const used=new Set([...roots[A],...roots[B],...roots[C],...roots[D]].map(c=>c>>1)),rest=labels.filter((_,i)=>!used.has(i)),base=new Int16Array(S);base.fill(S);
 for(const [r,wall]of [[C,0],[D,1]])for(const c of roots[r]){if(on(A,c>>1)||on(B,c>>1))continue;const len=na(c),d=ta(c),start=wall?S-len:0;for(let j=start;j<start+len;j++)base[j]-=d;}
 function orders(r,low,up){const fixed=roots[r].find(c=>c>>1===common(r,low)),last=roots[r].find(c=>c>>1===common(r,up)),others=roots[r].filter(c=>c!==fixed&&c!==last),o=[],list=[fixed];
  function build(remaining){if(!remaining.length){const full=list.concat(last),span=new Uint8Array(S);let at=0;
    for(const c of full){span.fill(na(c),at,at+ta(c));at+=ta(c);}if(at!==S)throw Error('perimeter length');o.push({full,span});return;}
   for(let i=0;i<remaining.length;i++){list.push(remaining[i]);build(remaining.filter((_,j)=>i!==j));list.pop();}}
  build(others);return o;}
 const left=orders(A,C,D),right=orders(B,C,D),allow=new Uint8Array(S+1);let subset=1n;for(const k of rest)subset|=subset<<BigInt(k)|subset<<BigInt(k+1);for(let i=0;i<=S;i++)allow[i]=Number(subset>>BigInt(i)&1n);
 const total=left.length*right.length,kept=[],output={total,tested:0,matched:0,kept};
 for(let j=0;j<total&&output.tested<cap;j++){const l=left[Math.floor(j/right.length)],r=right[j%right.length],ds=[];let prev=-1,ok=true;output.tested++;
  for(let u=0;u<S;u++){const d=base[u]-l.span[u]-r.span[u];if(d===prev)continue;if(d<0||!allow[d]){ok=false;break;}ds.push([u,d]);prev=d;}
  if(!ok)continue;ds.push([S,0]);for(const k of rest){let possible=false;for(const w of [k,k+1]){let len=0;for(let i=0;i<ds.length-1;i++){len=ds[i][1]>=w?len+ds[i+1][0]-ds[i][0]:0;if(len>=2*k+1-w){possible=true;break;}}if(possible)break;}if(!possible){ok=false;break;}}
  if(ok){output.matched++;if(kept.length<save)kept.push([l.full,r.full,ds]);}}
 return output;
}


function verifyStraightCutInputs(inputs){const L=inputs.labels,B=inputs.rootCodes,A=[],ord=[];for(const[id,q]of inputs.frames){A[id]=q;ord.push(id);}
 const results=[],pending=[];for(let off=0;off<ord.length;off+=850){let end=Math.min(ord.length,off+850);const parts=[];for(let begin=off;begin<end;begin+=40){const ids=ord.slice(begin,Math.min(end,begin+40)),v=straightFrames(376,L,B,A,ids,128,axisProfiles),r=realizeStraight(376,L,v.cases,rectangleCompletion,125);parts.push([begin,ids.length,v.stats,v.cases.length,r.placements,r.areaSelections,r.gated,r.cached,r.trials,r.nodes,r.caps.length,r.smallPositive.length,r.largeTrials,r.largeNodes,r.largeCaps.length,r.rescue,r.otherTrials,r.otherNodes,r.foundLarge.length]);
 if(r.answer)return {answer:r.answer};for(const[tag,arr]of [['small',r.caps],['large',r.largeCaps]])for(const item of arr)pending.push([tag,v.cases[item[0]],...item.slice(1)]);}results.push({range:[off,end],parts});}
 const cache=new Map(),final=[];function check(h,initial,items,cap){const key=h+'|'+initial.map(t=>t.join(',')).sort().join(';')+'|'+items.join(',')+'|'+cap;if(!cache.has(key))cache.set(key,rectangleCompletion(376,h,initial,items,cap));return cache.get(key);}
 for(let i=0;i<pending.length;i++){const [type,v,j,m]=pending[i];if(type!=='small')throw Error('unexpected unresolved large-band branch');const a=threeSides(376,v.height,L,v.small)[j],big=threeSides(376,376-v.height,L,v.large),smallPool=v.inner.filter((x,k)=>m>>k&1).map(k=>L[k]),bigPool=v.inner.filter((x,k)=>!(m>>k&1)).map(k=>L[k]);const row={i,scope:[v.ordinal,v.axis,v.height,j,m],tries:[],status:'limit'};
 for(const cap of[900,9000,90000,900000]){let left=check(v.height,a,smallPool,cap);if(!left.answer&&!left.limit){row.tries.push([cap,left.nodes,0]);row.status='small exhausted';break;}const right=big.map(t=>check(376-v.height,t,bigPool,cap));row.tries.push([cap,left.nodes,right.reduce((s,g)=>s+g.nodes,0)]);if(left.answer)row.small=left.answer;const found=right.find(g=>g.answer);if(found)row.large=found.answer;if(left.answer&&found)return{answer:[...left.answer,...found.answer.map(([k,x,y,w,h])=>[k,x,376-y-h,w,h])]};if(!found&&!right.some(g=>g.limit)){row.status='large exhausted';break;}}
 final.push(row);}return {results,pending,final};}
export {verifyStraightCutInputs,straightFrames,realizeStraight,rectangleCompletion,axisProfiles};
