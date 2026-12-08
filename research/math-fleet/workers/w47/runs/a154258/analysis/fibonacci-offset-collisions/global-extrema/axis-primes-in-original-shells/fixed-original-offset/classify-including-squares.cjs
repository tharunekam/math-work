function classifyFixed(h){
 let bound=36500317n*BigInt(h),H=BigInt(h),f=[0n,1n];while(f.at(-1)<=12n*bound)f.push(f.at(-1)+f.at(-2));const fs=new Set(f.slice(2)),sq=f.map(n=>n*n),ss=new Set(sq.slice(2));
 const squareIndex=sq.indexOf(H,2);const G=new Map;for(let i=2;f[i]<=bound;i++)for(let j=2;sq[j]<=bound;j++){if(!(f[i]%2n||f[j]%2n))continue;const x=f[i]+sq[j];if(!G.has(x))G.set(x,[]);G.get(x).push([i,j])}
 const original=G.get(H);if(!original)throw Error("not eligible");
 function axes(d){const a=[];for(let i=3;f[i]-f[i-1]<=d;i++){const z=f[i]-d;if(fs.has(z))a.push(["ordinary",i,f.indexOf(z,2)])}for(let i=3;sq[i]-sq[i-1]<=d;i++){const z=sq[i]-d;if(ss.has(z))a.push(["squared",i,sq.indexOf(z,2)])}return a}
 const exc=[];for(const [v,terms] of G){if(v===H||(v-H)%2n)continue;const signed=v-H,d=signed>0n?signed:-signed,a=axes(d);if(!a.length)continue;
 const on=original.some(([i,j])=>fs.has(v-sq[j])||ss.has(v-f[i]));const extraSquare=squareIndex>=2&&(ss.has(v)||(H%2n!==0n&&fs.has(v-H)));if(!on&&!extraSquare)exc.push({v:Number(v),delta:Number(H-v),original,alternative:terms,axis:a})}
 exc.sort((a,b)=>a.v-b.v);return {h,original,squareIndex:squareIndex>=2?squareIndex:null,height:String(bound),nonline_exceptions:exc,exit:0};
}
if(require.main===module)console.log(JSON.stringify(classifyFixed(Number(process.argv[2]||9)),null,2));
