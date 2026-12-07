function wallInputs(keys,side,margin){
 const big=keys.map((k,i)=>({k,i})).filter(t=>t.k>=margin),out=[],selected=[];
 const suffix=Array.from({length:big.length+1},()=>new Uint8Array(side+1));
 suffix[big.length][0]=1;
 for(let i=big.length-1;i>=0;i--){const k=big[i].k;for(let s=0;s<=side;s++)suffix[i][s]=suffix[i+1][s]||Number(s>=k&&suffix[i+1][s-k])||Number(s>k&&suffix[i+1][s-k-1]);}
 function choose(i,left,mask){
   if(left===0){out.push({codes:[...selected],mask});return}
   if(i>=big.length||!suffix[i][left])return;
   choose(i+1,left,mask);
   const{k,i:idx}=big[i];
   for(let turn=0;turn<2;turn++)if(k+turn<=left&&suffix[i+1][left-k-turn]){selected.push(2*idx+turn);choose(i+1,left-k-turn,mask|1<<idx);selected.pop()}
 }
 choose(0,side,0);
 return out;
}

function firstWallSetup(keys,side,margin){
 const max=2*(Math.max(...keys)+1),groups=Array.from({length:max+1},()=>[]),big=keys.reduce((m,k,i)=>k>=margin?m|1<<i:m,0);
 function choose(start,sum,count,mask){
   if(count)for(let w=sum;w<=Math.min(max,sum+count);w++)groups[w].push(mask);
   for(let j=start;j<keys.length;j++){if(sum+keys[j]>max)break;choose(j+1,sum+keys[j],count+1,mask|1<<j)}
 }
 choose(0,0,0,0);
 return {groups,big};
}

function wallFirstProfiles(keys,side,margin,input,bank){
 const row=input.codes.map(c=>{const i=c>>1,k=keys[i],w=k+(c&1);return{i,k,w,h:2*k+1-w}}),n=row.length;
 const least=Math.min(...row.map(v=>v.h)),active=row.map((v,i)=>v.h===least?i:-1).filter(i=>i>=0);
 if(active.length<1||active.length>2)throw Error("unexpected distinct oblong minimum multiplicity");
 const cache=new Map(),available=new Map();
 function subsets(w,edge){const id=2*w+Number(edge);if(!available.has(id))available.set(id,bank.groups[w].filter(m=>!(m&input.mask)&&(!edge||Boolean(m&bank.big))));return available.get(id)}
 function signature(perm){
   const a=perm.indexOf(active[0]),edgeA=a===0||a===n-1;
   if(active.length===1)return Number(edgeA);
   const b=perm.indexOf(active[1]),edgeB=b===0||b===n-1;
   if(Math.abs(a-b)===1)return 4+Number(edgeA||edgeB);
   return Number(edgeA)+2*Number(edgeB);
 }
 function test(sig){
   if(cache.has(sig))return cache.get(sig);let ok;
   const x=row[active[0]].w;
   if(active.length===1)ok=subsets(x,Boolean(sig)).length>0;
   else if(sig>=4)ok=subsets(x+row[active[1]].w,sig===5).length>0;
   else{const A=subsets(x,Boolean(sig&1)),B=subsets(row[active[1]].w,Boolean(sig&2));ok=A.some(a=>B.some(b=>!(a&b)))}
   cache.set(sig,ok);return ok;
 }
 const perm=Array.from({length:n},(_,i)=>i),hist=Array.from({length:6},()=>[0,0]);let total=0,survivors=0;
 function enumerate(i){
  if(i===n){if(row[perm[0]].k>row[perm[n-1]].k)return;const s=signature(perm),ok=test(s);hist[s][+ok]++;total++;survivors+=ok;return}
  for(let j=i;j<n;j++){[perm[i],perm[j]]=[perm[j],perm[i]];enumerate(i+1);[perm[i],perm[j]]=[perm[j],perm[i]]}
 }
 enumerate(0);return{total,survivors,hist,least,active:active.length};
}

function firstWallPredicate(keys,input,bank){
 let min=Infinity,active=[];
 for(const c of input.codes){const k=keys[c>>1],h=k+1-(c&1);if(h<min){min=h;active=[]}if(h===min)active.push(c)}
 const cache=new Map();
 function matches(s,edge){return bank.groups[s].filter(m=>!(m&input.mask)&&(!edge||Boolean(m&bank.big)))}
 return order=>{
 const a=order.indexOf(active[0]),edgeA=a===0||a===order.length-1,x=keys[active[0]>>1]+(active[0]&1);
 let key=Number(edgeA),y=null,together=false,edgeB=false;
 if(active.length===2){const b=order.indexOf(active[1]);edgeB=b===0||b===order.length-1;y=keys[active[1]>>1]+(active[1]&1);together=Math.abs(a-b)===1;key=together?4+Number(edgeA||edgeB):Number(edgeA)+2*Number(edgeB)}
 if(cache.has(key))return cache.get(key);
 let pass;
 if(y===null)pass=matches(x,edgeA).length>0;
 else if(together)pass=matches(x+y,edgeA||edgeB).length>0;
 else{const A=matches(x,edgeA),B=matches(y,edgeB);pass=A.some(p=>B.some(q=>!(p&q)))}
 cache.set(key,pass);return pass;
 };
}

function directFirstRefill(keys,side,margin,codes) {
 const tiles=codes.map(c=>{const k=keys[c>>1],w=k+(c&1);return{index:c>>1,w,h:2*k+1-w}});
 const low=Math.min(...tiles.map(t=>t.h)),occ=tiles.reduce((m,t)=>m|1<<t.index,0),gaps=[];let left=0;
 for(const t of tiles){if(t.h===low){if(gaps.length&&gaps.at(-1)[1]===left)gaps.at(-1)[1]+=t.w;else gaps.push([left,left+t.w]);}left+=t.w}
 function solve(i,x,used){
  if(i===gaps.length)return true;
  const right=gaps[i][1];
  if(x===right)return solve(i+1,i+1<gaps.length?gaps[i+1][0]:0,used);
  for(let j=0;j<keys.length;j++)if(!(used>>j&1))for(let b=0;b<2;b++){
    const w=keys[j]+b,r=x+w;if(r>right)continue;
    if(x&&x<margin||r<side&&r>side-margin)continue;
    if((x===0||r===side)&&w<margin)continue;
    if(solve(i,r,used|1<<j))return true;
  }
  return false;
 }
 return solve(0,gaps[0][0],occ);
}

function eachWallOrder(codes,action){
 const order=codes.slice(),n=order.length;
 function visit(i){
   if(i===n){if((order[0]>>1)<(order[n-1]>>1))action(order);return;}
   for(let j=i;j<n;j++){const v=order[i];order[i]=order[j];order[j]=v;visit(i+1);order[j]=order[i];order[i]=v}
 }
 visit(0);
}

function boundaryPrefixEngine(keys,side,margin,bank) {
 const n=keys.length, full=(1<<n)-1, rootCache=new Map(),profile=new Uint8Array(side),turns=[];
 for(let i=0;i<n;i++)for(let u=0;u<=1;u++)turns.push({k:keys[i],index:i,bit:1<<i,w:keys[i]+u,h:keys[i]+1-u});
 // The exact first-row subset table only rejects gaps whose full span the table represents.
 function possible(mask,length,wall){
   if(length>=bank.groups.length)return true;
   const key=(mask*256+length)*2+Number(wall);
   if(rootCache.has(key))return rootCache.get(key);
   const ok=bank.groups[length].some(m=>(m&mask)===m&&(!wall||Boolean(m&bank.big)));
   if(rootCache.size<180000)rootCache.set(key,ok);
   return ok;
 }
 function solve(codes,depthBeyondFirst,budget,externalTarget=null){
   let placed=0,x=0,earliest=side,largest=0;
   for(const c of codes){const t=turns[c];if(placed&t.bit)throw Error("repeated bottom tile");placed|=t.bit;profile.fill(t.h,x,x+t.w);x+=t.w;earliest=Math.min(earliest,t.h);largest=Math.max(largest,t.h)}
   if(x!==side)throw Error("bottom length");
   const target=externalTarget??Math.min(side,earliest+depthBeyondFirst),stack=[],residue=full&~placed;
   let nodes=0,limit=false,answer=false,path=null;
   function dfs(mask){
     if(nodes===budget){limit=true;return}
     nodes++;
     let y=side;
     for(let j=0;j<side;j++)if(profile[j]<y)y=profile[j];
     if(y>=target){answer=true;path=stack.map(t=>t.slice());return}
     if(y&&y<margin)return;
     let selected=null,best=Infinity;
     for(let j=0;j<side;){
       if(profile[j]!==y){j++;continue}
       const start=j;while(j<side&&profile[j]===y)j++;const end=j;
       if(!possible(mask,end-start,start===0||end===side))return;
       const options=[];
       for(const t of turns){
         const right=start+t.w,top=y+t.h;
         if(!(mask&t.bit)||right>end||top>side)continue;
         if((start!==0&&start<margin)||(right!==side&&side-right<margin)||(top!==side&&side-top<margin))continue;
         if((start===0||right===side)&&t.w<margin||top===side&&t.h<margin)continue;
         if(right<end&&!possible(mask&~t.bit,end-right,end===side))continue;
         options.push(t);
       }
       if(!options.length)return;
       if(options.length<best){best=options.length;selected={start,options};}
     }
     const start=selected.start;
     selected.options.sort((a,b)=>b.w-a.w||b.h-a.h);
     for(const t of selected.options){profile.fill(y+t.h,start,start+t.w);stack.push([t.k,start,y,t.w,t.h]);
       dfs(mask&~t.bit);stack.pop();profile.fill(y,start,start+t.w);if(answer||limit)return;}
   }
   dfs(residue);return{nodes,state:answer?"prefix":limit?"limit":"impossible",path,target,largest};
 }
 return {solve};
}

function pocketCache(keys, margin, budget, longest=2) {
  const options=keys.flatMap((k,i)=>[0,1].map(v=>({k,w:k+v,h:k+1-v,bit:1<<i})));
  const cache=new Map();let built=0,states=0,limited=0;
  function get(sequence,leftWall,rightWall,flank) {
    if(sequence.length>longest)return null;
    const low=Math.min(...sequence.map(t=>t.h)),height=flank-low,width=sequence.reduce((n,t)=>n+t.w,0);
    if(height<=0)return [0];
    // All interior pockets have both vertical cuts in [margin,S-margin]. A wall pocket uses its actual end.
    const signature=sequence.map(t=>t.code).join(".")+"/"+Number(leftWall)+Number(rightWall)+"/"+height;
    if(cache.has(signature))return cache.get(signature);
    const floor=new Uint8Array(width);let x=0,blocked=0;
    for(const t of sequence){floor.fill(t.h-low,x,x+t.w);x+=t.w;blocked|=1<<t.i}
    let nodes=0,cut=false,masks=[];
    function visit(used){
      if(nodes===(Array.isArray(budget)?budget[sequence.length-1]:budget)){cut=true;return}nodes++;
      if(masks.some(m=>(used&m)===m))return;
      let y=height,start=-1;
      for(let j=0;j<width;j++)if(floor[j]<y){y=floor[j];start=j}
      if(start<0){masks=masks.filter(m=>(m&used)!==used);masks.push(used);return}
      let end=start+1;while(end<width&&floor[end]===y)end++;
      for(const t of options){
        if((blocked|used)&t.bit)continue;const right=start+t.w;
        if(right>end)continue;
        if(leftWall&&(start===0?t.w<margin:start<margin))continue;
        if(rightWall&&(right===width?t.w<margin:width-right<margin))continue;
        floor.fill(Math.min(height,y+t.h),start,right);visit(used|t.bit);floor.fill(y,start,right);if(cut)return;
      }
    }
    visit(0);states+=nodes;built++;limited+=Number(cut);
    const result=cut?null:masks;cache.set(signature,result);return result;
  }
  function consider(codes,occupied){
    const row=codes.map(code=>{const i=code>>1,k=keys[i],w=k+(code&1);return{code,i,w,h:2*k+1-w}});
    const n=row.length,groups=[];
    for(let a=0;a<n;a++)for(let end=a+1;end<=Math.min(a+longest,n);end++){
      if(a===0&&end===n)continue;
      const before=a?row[a-1].h:Infinity,after=end<n?row[end].h:Infinity,time=Math.min(before,after);
      const local=row.slice(a,end);if(local.some(t=>t.h>=time))continue;
      const opts=get(local,a===0,end===n,time);if(opts===null)continue;
      const allowed=opts.filter(m=>!(m&occupied));if(!allowed.length)return false;
      groups.push({a,end,allowed});
    }
    // Disjoint tangent spans cannot use the same rectangle, even at different normal depths.
    for(let g=0;g<groups.length;g++)for(let j=0;j<g;j++){
      const p=groups[g],q=groups[j];
      if(p.a<q.end&&q.a<p.end)continue;
      if(!p.allowed.some(m=>q.allowed.some(k=>!(k&m))))return false;
    }
    return true;
  }
  return{get,consider,stats:()=>({built,states,limited})};
}

function cleanWallSlice(keys,roots,start,count,bank,cache) {
 const end=Math.min(roots.length,start+count),details=[];
 let total=0,survivors=0,firstPass=0;
 for(let i=start;i<end;i++){
   const r=roots[i],first=firstWallPredicate(keys,r,bank);
   let local=0,early=0,n=0;eachWallOrder(r.codes,order=>{
     n++;if(!first(order))return;early++;
     if(cache.consider(order,r.mask))local++;
   });
   total+=n;firstPass+=early;survivors+=local;details.push([n,early,local]);
 }
 return{start,count:end-start,total,firstPass,survivors,details};
}

function profileSlice(keys,side,margin,roots,from,count,depth,nodes,model) {
 const out={from,count:Math.min(count,roots.length-from),depth,budget:nodes,total:0,impossible:0,prefix:0,limit:0,nodes:0,firstFeasible:null,bySize:{},refill:[]};
 for(let i=from;i<from+out.count;i++){
   const entry=roots[i];let pass=0,capped=0,states=0;
   eachWallOrder(entry.codes,word=>{
     const q=model.solve(word,depth,nodes);
     ++out.total;++out[q.state];out.nodes+=q.nodes;states+=q.nodes;
     if(q.state==="prefix"){pass++;if(!out.firstFeasible)out.firstFeasible={i,word:word.slice(),target:q.target,path:q.path}}
     if(q.state==="limit")capped++;
     const s=String(word.length);if(!out.bySize[s])out.bySize[s]={impossible:0,prefix:0,limit:0};out.bySize[s][q.state]++;
   });
   out.refill.push([pass,capped,states]);
 }
 return out;
}

export {wallInputs, firstWallSetup, wallFirstProfiles, firstWallPredicate, directFirstRefill, eachWallOrder, boundaryPrefixEngine, pocketCache, cleanWallSlice, profileSlice};
