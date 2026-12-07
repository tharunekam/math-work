function degreeTerm171(sys){
 const n=12,full=4095,V=Array.from({length:12},(_,i)=>i),pc=new Uint8Array(4096);for(let m=1;m<=full;m++)pc[m]=1+pc[m&(m-1)];
 const H=new Set(sys.H),h=V.map(i=>sys.H.filter(t=>t>>i&1).length),ordinary=V.map(()=>0),R=sys.R,deg=R.map(x=>pc[x]),N=V.map(i=>V.reduce((s,v)=>s|((R[v]>>i&1)<<v),0));let total=0;
 for(let i=0;i<12;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){const t=1<<i|1<<j|1<<k;if(H.has(t)||[i,j,k].some(v=>(R[v]&(t^(1<<v)))===(t^(1<<v))))continue;total++;ordinary[i]++;ordinary[j]++;ordinary[k]++;}
 if(total!==132||H.size!==8)throw Error("wrong parent");const old=V.map(i=>ordinary[i]-h[i]),w=new Uint8Array(4096),B=Array.from({length:13},()=>Array(13).fill(0));for(let a=0;a<13;a++){B[a][0]=B[a][a]=1;for(let b=1;b<a;b++)B[a][b]=B[a-1][b-1]+B[a-1][b];}
 for(let m=1;m<=full;m++){const b=m&-m;w[m]=w[m^b]+deg[31-Math.clz32(b)];}let costMatches=0,degreeTuples=0,degreeIO=0;
 for(let I=0;I<=full;I++)for(let k=0;k<=12-pc[I];k++)if(w[I]+k*(k-1)/2===25){costMatches+=B[12-pc[I]][k];const base=V.map(i=>old[i]-26-pc[I&N[i]]-((I>>i&1)?deg[i]:0));let need=0,allowed=0,good=true;
 for(const i of V){const x=base[i],y=x-k+1,off=x>=0&&x<=6,on=!(I>>i&1)&&y>=0&&y<=6;if(!off&&!on){good=false;break;}if(!off)need|=1<<i;if(on)allowed|=1<<i;}
 if(!good||pc[need]>k||pc[allowed]<k)continue;const free=allowed^need;for(let m=free;;m=(m-1)&free){if(pc[m]+pc[need]===k){const O=m|need,a=base.map((x,i)=>x-(O>>i&1)*(k-1));if(a.reduce((t,x)=>t+x,0)!==10)throw Error("sum a");
 const odd=V.filter(i=>a[i]&1),classes=odd.length===2?[odd]:odd.length===0?V.map(i=>[i,i]):[];let hit=0;for(const [u,v]of classes){const x=V.map(i=>(a[i]-(i===u)-(i===v))/2);if(x.every((v,i)=>v>=0&&v<=2&&37+a[i]-v+h[i]>=39)&&x.reduce((t,v)=>t+v,0)===4)hit++;}degreeTuples+=hit;degreeIO+=+(hit>0);}
 if(!m)break;}}
 return {costMatches,degreeTuples,degreeIO};}
module.exports={degreeTerm171};