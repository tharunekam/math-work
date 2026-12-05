// Exhaustive disjoint homogeneous palette search for excluded size 16.
// Rows have three internal, three attachment and three cross modes as documented.
const search=(ts,start,end,bmax=80,dmax=80)=>{let found={};const f=new Int8Array(9),cap=17,limits=new Int16Array(cap*cap); const tr=n=>n*(n-1)/2,md=(f,n)=>f===0?0:f===1?+(n>0):n;let trials=0;
for(let code=start;code<end;code++){let t=code;for(let i=0;i<9;i++){f[i]=t%3;t=t/3|0}
const A=f[0]===2?1:0;const B=f[2]===2?1:0;const AB=f[6]===2?1:0;
const ax=Array.from({length:17},(_,i)=>md(f[0],tr(i))+md(f[1],i));
const by=Array.from({length:bmax+1},(_,i)=>md(f[2],tr(i))+md(f[3],i));
const dz=Array.from({length:dmax+1},(_,i)=>md(f[4],tr(i))+md(f[5],i));
for(let y=0;y<17;y++)for(let z=0;z<17;z++){const ind=y*cap+z;let top=Math.min(y?limits[ind-cap]:32767,z?limits[ind-1]:32767);const c=1+by[y]+dz[z]+md(f[8],y*z);if(c<=16){for(let x=0;x<=16&&x<top;x++){const v=c+ax[x]+md(f[6],x*y)+md(f[7],x*z);if(v===16){top=x;break}if(v>16)break}}limits[ind]=top}
for(let b=0;b<=bmax;b++){const cy=by[b];for(let d=0;d<=Math.min(dmax,b);d++){const limit=limits[Math.min(16,b)*17+Math.min(16,d)];const lo=Math.max(b,2);if(limit<=lo)break;const base=1+cy+dz[d]+md(f[8],b*d)+(f[0]===1)+(f[1]===1)+(f[6]===1&&b>0)+(f[7]===1&&d>0);const l=(f[1]===2)+(f[6]===2?b:0)+(f[7]===2?d:0),low=base+A*tr(lo)+l*lo;if(low>3149)break;if(!A&&!l&&!ts.includes(base))continue;for(const c of ts){if(c<low)continue;let a;if(A){const u=2*l-1;a=Math.round((Math.sqrt(u*u+8*(c-base))-u)/2)}else if(l){a=(c-base)/l;if(a!==Math.floor(a))continue}else if(c===base)a=lo;else continue;if(a<lo||a>=limit||a+b+d>2*c||base+A*tr(a)+l*a!==c)continue;trials++;const cost=(a+1)*(b+1)*(d+1);if(!found[c]||found[c].cost>cost)found[c]={c,m:16,sizes:[a,b,d],modes:[...f],cost}}}}
}return {found,trials}};
const targets=[301,379,436,454,517,529,619,631,655,692,730,769,809,850,935,947,979,1070,1117,1214,1315,1367,1474,1529,1642,1819,2005,2134,2335,2545,3149];
const out=search(targets,0,19683,80,80);
if(Object.keys(out.found).length||out.trials)throw Error("Unexpected homogeneous witness");
console.log(JSON.stringify({testedModeVectors:19683,normalizedClassBound:80,targets,found:out.found}));
