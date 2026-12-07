export function perimeterSampler(S,L,roots) {
 const bit=L.map((_,i)=>1n<<BigInt(i)),m=roots.map(r=>r.reduce((v,c)=>v|bit[c>>1],0n)),rot=roots.map(r=>r.reduce((v,c)=>c&1?v|bit[c>>1]:v,0n));
 const single=a=>a!==0n&&(a&(a-1n))===0n;
 const validCorner=(a,b)=>{const common=m[a]&m[b];return single(common)&&!!((rot[a]^rot[b])&common);};
 const cnt=roots.length;let seed=0x42911635;const random=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);};
 const picked=(a,b)=>{const z=m[a]&m[b];return z.toString(2).length-1;};
 function shuffle(a){for(let i=a.length-1;i>0;i--){const j=random(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
 function border(r,u,v){const codes=roots[r],lo=codes.find(c=>c>>1===u),hi=codes.find(c=>c>>1===v);if(lo===undefined||hi===undefined||u===v)throw Error('corner identities');return [lo,...shuffle(codes.filter(c=>c!==lo&&c!==hi)),hi];}
 function candidates(trials,each,callback){const count={trials,pairs:0,cornerPairs:0,quadruples:0,arranged:0,disjoint:0,byInterior:{}};
  for(let z=0;z<trials;z++){let A=random(cnt),B=random(cnt);if(m[A]&m[B])continue;count.pairs++;const transversal=[];for(let j=0;j<cnt;j++)if(validCorner(A,j)&&validCorner(B,j))transversal.push(j);count.cornerPairs+=transversal.length;
   for(let j=0;j<each&&transversal.length>1;j++){const C=transversal[random(transversal.length)],D=transversal[random(transversal.length)];if(m[C]&m[D])continue;count.quadruples++;
    const bl=picked(A,C),br=picked(B,C),tl=picked(A,D),tr=picked(B,D);
    const positions=[],actual=new Map();let good=true;
    function install(list,axis,wall){let at=0;for(const c of list){const i=c>>1,k=L[i],long=k+(c%2),span=2*k+1-long,box=axis?[k,at,wall?S-long:0,span,long]:[k,wall?S-long:0,at,long,span];at+=span;
     if(actual.has(k)){if(actual.get(k).some((v,i)=>v!==box[i]))good=false;continue;}const[,x,y,w,h]=box;for(const[,X,Y,W,H]of positions)if(x<X+W&&X<x+w&&y<Y+H&&Y<y+h){good=false;break;}if(!good)break;actual.set(k,box);positions.push(box);}
     if(good&&at!==S)throw Error('edge span');}
    count.arranged++;install(border(A,bl,tl),0,0);if(!good)continue;install(border(B,br,tr),0,1);if(!good)continue;
    install(border(C,bl,br),1,0);if(!good)continue;install(border(D,tl,tr),1,1);if(!good)continue;count.disjoint++;
    const rest=L.filter(k=>!actual.has(k));count.byInterior[rest.length]=(count.byInterior[rest.length]??0)+1;callback(positions,rest,[A,B,C,D]);}
  }return count;}
 return{candidates};
}

export function perimeterCompletion(S,initial,inventory,cap=2000) {
 const pos=initial.map(t=>t.slice()),pool=inventory.slice().sort((a,b)=>b-a),out={nodes:0,parity:0,strip:0,capacity:0,corner:0,limit:false,answer:null};
 function check(){if(out.nodes>=cap){out.limit=true;return;}out.nodes++;if(!pool.length){out.answer=pos.map(t=>t.slice());return;}
  let Xcharge=0,Ycharge=0;for(const[k,x,y,w,h] of pos){if(w%2)Xcharge+=(x%2?-h:h);if(h%2)Ycharge+=(y%2?-w:w);}
  let signed=1n,weight=0,edges=1n;for(const k of pool){const e=k+(k%2);weight+=e;signed|=signed<<BigInt(e);edges|=(edges<<BigInt(k))|(edges<<BigInt(k+1));}
  function attainable(v){const d=weight+v;return d>=0&&d%2===0&&!!(signed>>BigInt(d/2)&1n);}
  if(!attainable(-Xcharge-Ycharge)||!attainable(-Xcharge+Ycharge)){out.parity++;return;}
  const xs=[...new Set([0,S,...pos.flatMap(q=>[q[1],q[1]+q[3]])])].sort((a,b)=>a-b),ys=[...new Set([0,S,...pos.flatMap(q=>[q[2],q[2]+q[4]])])].sort((a,b)=>a-b);
  const W=xs.length-1,H=ys.length-1,grid=new Uint8Array(W*H);for(const[,x,y,w,h]of pos){const a=xs.indexOf(x),b=xs.indexOf(x+w),c=ys.indexOf(y),d=ys.indexOf(y+h);for(let j=c;j<d;j++)grid.fill(1,j*W+a,j*W+b);}
  function axis(horizontal){const Nx=horizontal?W:H,Ny=horizontal?H:W,X=horizontal?xs:ys,Y=horizontal?ys:xs,spaces=new Int32Array(S+1);
   for(let j=0;j<Ny;j++){let open=-1;for(let i=0;i<=Nx;i++){const used=i===Nx||grid[horizontal?j*W+i:i*W+j];if(!used&&open<0)open=i;if(used&&open>=0){const d=X[i]-X[open];if(!(edges>>BigInt(d)&1n)){out.strip++;return false;}spaces[d]+=d*(Y[j+1]-Y[j]);open=-1;}}}
   let cells=0,needed=0,prev=S+1;for(const k of pool){for(let d=prev-1;d>=k;d--)cells+=spaces[d];needed+=k*(k+1);if(needed>cells){out.capacity++;return false;}prev=k;}return true;}
  if(!axis(true)||!axis(false))return;
  let choices=null;for(let j=0;j<H;j++)for(let i=0;i<W;i++)if(!grid[j*W+i])for(const dx of [1,-1]){
   if(dx===1?(i&& !grid[j*W+i-1]):(i+1<W&&!grid[j*W+i+1]))continue;
   for(const dy of [1,-1]){if(dy===1?(j&&!grid[(j-1)*W+i]):(j+1<H&&!grid[(j+1)*W+i]))continue;
    const px=xs[i+(dx===-1)],py=ys[j+(dy===-1)],moves=[];let beaten=false;
    for(let idx=0;idx<pool.length;idx++){const k=pool[idx];for(const w of [k,k+1]){const h=2*k+1-w,x=dx===1?px:px-w,y=dy===1?py:py-h;
     if(x<0||y<0||x+w>S||y+h>S)continue;if(pos.some(([,X,Y,A,B])=>x<X+A&&X<x+w&&y<Y+B&&Y<y+h))continue;
     moves.push([idx,[k,x,y,w,h]]);if(choices&&moves.length>=choices.length){beaten=true;break;}}if(beaten)break;}
    if(beaten)continue;if(!moves.length){out.corner++;return;}choices=moves;
   }}
  if(!choices)throw Error('empty corner domain');for(const[idx,box]of choices){const k=pool[idx];pool.splice(idx,1);pos.push(box);check();pos.pop();pool.splice(idx,0,k);if(out.limit||out.answer)return;}
 }
 const keys=new Set(pos.map(t=>t[0]).concat(pool));if(keys.size!==pos.length+pool.length||[...keys].reduce((s,k)=>s+k*(k+1),0)!==S*S)throw Error("inventory area");check();return out;
}

export function axisProfiles(S,labels,roots,quad,axis,cap=10000,save=12) {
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

export function profileFit(extent,labels,segments,cap=3000,hint=null) {
 const need=new Int16Array(extent);for(let i=0;i+1<segments.length;i++)need.fill(segments[i][1],segments[i][0],segments[i+1][0]);const expected=labels.reduce((s,k)=>s+k*(k+1),0);if(need.reduce((s,x)=>s+x,0)!==expected)throw Error("profile area");const remaining=labels.slice().sort((a,b)=>b-a),path=[],memo=new Set();
 const out={nodes:0,status:"exhausted",answer:null};function visit(){if(out.nodes>=cap){out.status="limit";return true;}out.nodes++;if(!remaining.length){if(need.some(x=>x))throw Error("profile excess");out.status="projection";out.answer=path.map(t=>t.slice());return true;}
  const ranges=[];for(let i=0;i<extent;){if(!need[i]){i++;continue;}let j=i+1;while(j<extent&&need[j])j++;ranges.push([i,j]);i=j;}
  let key=remaining.join(",")+"|";for(let i=0;i<extent;i++)if(i===0||need[i]!==need[i-1])key+=String.fromCharCode(i,need[i]);if(memo.has(key))return false;
  let available=1n;for(const k of remaining)available|=available<<BigInt(k)|available<<BigInt(k+1);
  for(let x=0;x<extent;x++)if((!x||need[x]!==need[x-1])&&!(available>>BigInt(need[x])&1n))return false;
  let best=null;for(const [a,b]of ranges)for(const reverse of [false,true]){const d=need[reverse?b-1:a],choices=[];for(const k of remaining)for(const w of [k,k+1]){const h=2*k+1-w,start=reverse?b-h:a;
    if(h>b-a||w>d)continue;let ok=true;for(let p=start;p<start+h;p++)if(need[p]<w){ok=false;break;}if(ok&&(!hint||hint(k,start,w,h)))choices.push([k,start,w,h]);}
   if(!choices.length)return false;if(!best||choices.length<best.length)best=choices;}
  for(const [k,x,w,h]of best){const idx=remaining.indexOf(k);remaining.splice(idx,1);for(let j=x;j<x+h;j++)need[j]-=w;path.push([k,x,w,h]);const stop=visit();path.pop();for(let j=x;j<x+h;j++)need[j]+=w;remaining.splice(idx,0,k);if(stop)return true;}if(memo.size<30000)memo.add(key);return false;}
 visit();return out;
}

export function expandBoundary(S,L,edges) {const chosen=new Map(),p=[];for(let wall=0;wall<4;wall++){let tangential=0;for(const c of edges[wall]){const i=c>>1,k=L[i],w=k+c%2,h=2*k+1-w;const t=wall<2?[k,wall?S-w:0,tangential,w,h]:[k,tangential,wall===3?S-w:0,h,w];tangential+=h;
  const old=chosen.get(k);if(old){if(old.some((v,j)=>v!==t[j]))return null;continue;}const[,x,y,W,H]=t;if(p.some(([,a,b,A,B])=>x<a+A&&a<x+W&&y<b+B&&b<y+H))return null;chosen.set(k,t);p.push(t);}if(tangential!==S)throw Error("boundary span");}
 return{p,r:L.filter(k=>!chosen.has(k))};}
