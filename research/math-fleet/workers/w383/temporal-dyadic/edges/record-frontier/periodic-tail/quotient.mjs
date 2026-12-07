function scan(p,cap=100000){
 const P=BigInt(p),full=(1n<<P)-1n,odd=full/3n*2n;
 const mod4=p>=4?Array.from({length:4},(_,i)=>(full/15n)<<BigInt(i)): [];
 const parity=x=>{for(let h=P/2n;h;h/=2n)x^=x>>h;return Number(x&1n)};
 const key=(a,b)=>{let best=(a<<P)|b,aa=a,bb=b;for(let i=1;i<p;i++){aa=(aa>>1n)|((aa&1n)<<(P-1n));bb=(bb>>1n)|((bb&1n)<<(P-1n));if(aa===a&&bb===b)break;let z=(aa<<P)|bb;if(z<best)best=z;}return best;}, seen=new Map(),queue=[],levels=[],adj=[],oddStates=[],fourCases={};
 function put(a,b,d){let k=key(a,b),id=seen.get(k);if(id!=null)return id;id=queue.length;seen.set(k,id);queue.push([a,b,d]);levels[d]=(levels[d]||0)+1;return id;}
 put(full,odd,1);put(full,full^odd,1);
 let pos=0;
 for(;pos<queue.length;pos++){
  let [a,b,d]=queue[pos],f=a|b;
  if(parity(f)){oddStates.push(pos);adj[pos]=[];const w=b^full;
   if(p>=4){for(let sh=0;sh<2;sh++)if(!(w&(sh?odd:full^odd))){const c=''+parity(w&mod4[(sh+1)%4])+parity(w&mod4[(sh+3)%4]);fourCases[c]=(fourCases[c]||0)+1;}}
  }else{
   for(let s=1n;s<P;s*=2n)f=(f^(f<<s))&full;
   let c=(f<<1n)&full;adj[pos]=[put(b,c,d+1),put(b,c^full,d+1)];
  }if(queue.length>cap)break;
 }
 const min=oddStates.length?Math.min(...oddStates.slice(0,10).map(i=>queue[i][2]+1)):null;
 const ans={p,complete:queue.length===pos,states:queue.length,oddStates:oddStates.length,minFrontier:min,expanded_widths:levels,fourCases};
 if(!ans.complete)return ans;
 // Kosaraju without recursion. Keep the two distinct choices even when their
 // endpoints lie in the same component.
 const n=adj.length,back=Array.from({length:n},()=>[]),order=[],done=new Uint8Array(n);
 for(let v=0;v<n;v++)for(const w of adj[v])back[w].push(v);
 for(let v=0;v<n;v++)if(!done[v]){let st=[[v,0]];done[v]=1;while(st.length){let q=st.at(-1),i=q[0];if(q[1]<adj[i].length){let w=adj[i][q[1]++];if(!done[w]){done[w]=1;st.push([w,0]);}}else{order.push(i);st.pop();}}}
 const cc=new Int32Array(n).fill(-1),comps=[];
 for(const v of order.reverse())if(cc[v]<0){const id=comps.length,vv=[],st=[v];cc[v]=id;while(st.length){let x=st.pop();vv.push(x);for(let y of back[x])if(cc[y]<0){cc[y]=id;st.push(y);}}comps.push(vv);}
 const cycles=comps.filter(s=>s.length>1||adj[s[0]].includes(s[0]));
 ans.cyclic_components=cycles.map(s=>[s.length,s.some(v=>adj[v].filter(w=>cc[w]===cc[v]).length>1)]);
 const live=new Uint8Array(n),st=cycles.flat();for(let v of st)live[v]=1;for(let i=0;i<st.length;i++){for(const v of back[st[i]])if(!live[v]){live[v]=1;st.push(v);}}
 ans.infinite_extension_states=st.length;ans.branching_live_states=st.filter(v=>adj[v].filter(w=>live[w]).length>1).length;
 return ans;
}
console.log(JSON.stringify([2,4,8,16,32,64].map(p=>scan(p)),null,2));
