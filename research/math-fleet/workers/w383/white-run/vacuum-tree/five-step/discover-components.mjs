function doubleTargetGraph(r=4,cap=200000){
 const n=4**r,nBig=BigInt(n),mask=n-1,T=[[],[]];
 for(let x=0;x<n;x++){let p=x<<1;for(let j=0;j<r;j++)p^=(p>>>1)|(p>>>2);for(let b=0;b<2;b++)T[b].push(((x<<1)&mask)|((p&1)^b))}
 const macros=[[0],[1],[0,1,0],[1,0,0]];
 const tables=macros.map(w=>Array.from({length:n},(_,x)=>w.reduce((s,b)=>T[b][s],x)));
 const chunk=tables.map(table=>Array.from({length:n/8},(_,i)=>{let a=Array(256).fill(0n);for(let j=1;j<256;j++){const z=j&-j;a[j]=a[j^z]|(1n<<BigInt(table[8*i+31-Math.clz32(z)]))}return a}));
 function move(S,b){let w=0n,j=0;for(let m=S;m;m>>=8n)w|=chunk[b][j++][Number(m&255n)];return w}
 const full=(1n<<nBig)-1n,keys=[(full<<nBig)|full],pos=new Map([[keys[0],0]]),graph=[];
 for(let i=0;i<keys.length;i++){const A=keys[i]>>nBig,B=keys[i]&full,u=move(A,2),v=move(B,3),acts=[[move(A,0),move(B,1)],[v,u],[u,v]],a=[-1,-1,-1];
 for(let t=0;t<3;t++){let [u,v]=acts[t];if(!(u&(u-1n))||!(v&(v-1n)))continue;let key=(u<<nBig)|v,j=pos.get(key);if(j==null){j=keys.length;pos.set(key,j);keys.push(key);if(keys.length>cap)return {capped:true,cap,processed:i};}a[t]=j;}graph.push(a);}
 const rev=keys.map(()=>[]);for(let i=0;i<keys.length;i++)for(let j of graph[i])if(j>=0)rev[j].push(i);
 let seen=new Uint8Array(keys.length),done=[];for(let i=0;i<keys.length;i++){if(seen[i])continue;let st=[[i,0]];seen[i]=1;while(st.length){let p=st.at(-1);if(p[1]===3){done.push(p[0]);st.pop();continue}let j=graph[p[0]][p[1]++];if(j>=0&&!seen[j]){seen[j]=1;st.push([j,0])}}}
 const comps=[],cid=new Int32Array(keys.length).fill(-1);for(let i=done.length-1;i>=0;i--){let a=done[i];if(cid[a]>=0)continue;let C=[],s=[a],id=comps.length;cid[a]=id;while(s.length){let v=s.pop();C.push(v);for(let j of rev[v])if(cid[j]<0){cid[j]=id;s.push(j)}}comps.push(C)}
 const cyc=comps.filter(C=>C.length>1||graph[C[0]].includes(C[0]));
 return {masks:keys.length,cyclic:cyc.map(C=>{let no=new Set(C),words=['0','110','111'],w='',branch=C.some(i=>graph[i].filter(j=>no.has(j)).length>1);if(!branch){let i=C[0];do{let t=graph[i].findIndex(j=>no.has(j));w+=words[t];i=graph[i][t]}while(i!==C[0])};let A=keys[C[0]]>>nBig,B=keys[C[0]]&full;
 const ranks=[A,B].map(x=>x.toString(2).replace(/0/g,'').length);
 let order4=[],gcdLength=0,orbitStates=0,base=C[0];
 if(ranks[0]===2&&ranks[1]===2){
 let slots=[...Array(2*n).keys()].filter(s=>((s<n?A:B)>>BigInt(s%n))&1n);
 const g=(a,b)=>b?g(b,a%b):Math.abs(a);
 let Q=[[base,slots,0]],seen=new Map([[base+':'+slots.join(','),0]]);
 for(let z=0;z<Q.length;z++){let [q,vals,d]=Q[z];if(q===base){let perm=vals.map(v=>slots.indexOf(v));if(perm.some((j,i)=>perm[perm[i]]!==i))order4.push(d);}
 for(let token=0;token<3;token++){let v=graph[q][token];if(!no.has(v))continue;
 let tt=token===0?[0,1]:[2,3];
 let vals2=vals.map(s=>{let tr=s>=n?1:0;return ((tr^(token===1?1:0))*n)+tables[tt[tr]][s%n]});
 let key=v+':'+vals2.join(','),old=seen.get(key),next=d+(token===0?1:3);
 if(old==null){seen.set(key,next);Q.push([v,vals2,next])}else gcdLength=g(gcdLength,next-old);}}
 orbitStates=Q.length;order4=order4.map(j=>({exampleLength:j,modulus:gcdLength,residue:j%gcdLength}));
 }
 return {size:C.length,branch,w,ranks,gcdLength,orbitStates,order4};})};
}
console.log(JSON.stringify(doubleTargetGraph(4,600000),null,2));
