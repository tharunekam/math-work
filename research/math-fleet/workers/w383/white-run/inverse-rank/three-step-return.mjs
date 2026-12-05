function imageSCC(t,k,cap=100000){
 const n=4**t,mask=n-1,T=[[],[]];for(let x=0;x<n;x++){let p=x<<1;for(let j=0;j<t;j++)p^=(p>>>1)|(p>>>2);for(let b=0;b<2;b++)T[b].push(((x<<1)&mask)|((p&1)^b))}
 const chunk=T.map(table=>Array.from({length:n/8},(_,i)=>{let a=Array(256).fill(0n);for(let j=1;j<256;j++){const z=j&-j;a[j]=a[j^z]|(1n<<BigInt(table[8*i+31-Math.clz32(z)]))}return a}));
 function move(S,b){let w=0n,j=0;for(let m=S;m;m>>=8n)w|=chunk[b][j++][Number(m&255n)];return w}
 function enough(a){for(let z=0;z<k;z++){if(!a)return false;a&=a-1n}return true}
 const full=(1n<<BigInt(n))-1n,words=[full],pos=new Map([[full,0]]),graph=[],rev=[],indeg=[];
 for(let i=0;i<words.length;i++){const S=words[i],a=[-1,-1];for(let b=0;b<2;b++){const N=move(S,b);if(!enough(N))continue;let j=pos.get(N);if(j==null){j=words.length;pos.set(N,j);words.push(N);if(words.length>cap)return {capped:true,cap,processed:i};}a[b]=j;}graph.push(a)}
 for(let i=0;i<words.length;i++)rev.push([]);for(let i=0;i<words.length;i++)for(let j of graph[i])if(j>=0)rev[j].push(i);
 let visited=new Uint8Array(words.length),order=[];for(let i=0;i<words.length;i++){if(visited[i])continue;let st=[[i,0]];visited[i]=1;while(st.length){let x=st.at(-1);if(x[1]>=2){order.push(x[0]);st.pop();continue}let j=graph[x[0]][x[1]++];if(j>=0&&!visited[j]){visited[j]=1;st.push([j,0])}}}
 const cc=[],id=new Int32Array(words.length).fill(-1);for(let i=order.length-1;i>=0;i--){let v=order[i];if(id[v]>=0)continue;let C=[],s=[v],h=cc.length;id[v]=h;while(s.length){const x=s.pop();C.push(x);for(let j of rev[x])if(id[j]<0){id[j]=h;s.push(j)}}cc.push(C);}
 const cyc=cc.filter(C=>C.length>1||graph[C[0]].includes(C[0]));return {count:words.length,components:cyc.map(C=>{let idx=new Set(C),branch=C.some(i=>graph[i].every(v=>idx.has(v))),word='';if(!branch){let i=C[0];do{let b=idx.has(graph[i][0])?0:1;word+=b;i=graph[i][b];}while(i!==C[0]);}const base=C[0],elems=[...Array(n).keys()].filter(i=>(words[base]>>BigInt(i))&1n);
let grp=[],permtype=[];if(elems.length===4){
 let q=[[base,elems]],seen=new Set([base+':'+elems.join(',')]);for(let z=0;z<q.length;z++){let [v,vals]=q[z];
 if(v===base){let perm=vals.map(e=>elems.indexOf(e));let h=0,types=[];for(let j=0;j<4;j++)if(!(h&(1<<j))){let a=j,m=0;while(!(h&(1<<a))){h|=1<<a;m++;a=perm[a]}types.push(m)}grp.push(perm.join(''));permtype.push(types.sort().join(''))}
 for(let b=0;b<2;b++)if(idx.has(graph[v][b])){let vals2=vals.map(a=>T[b][a]),j=graph[v][b],key=j+':'+vals2.join(',');if(!seen.has(key)){seen.add(key);q.push([j,vals2])}}}
}
return {size:C.length,branch,word,rank:elems.length,group:grp.length,types:[...new Set(permtype)]}})};
}
console.log(JSON.stringify(imageSCC(3,4),null,2));
