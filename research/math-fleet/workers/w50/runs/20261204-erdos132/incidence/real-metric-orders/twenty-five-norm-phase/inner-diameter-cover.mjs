// Digit multiplicities with no assumptions on the occupied support apart from its size.
const sharpUnit=[0,0,1,3,5,7,9,12,14,18,20,23,27,30,33,37,41,43,46,50,54,57];
const unitCache=[new Map(),new Map()];
function unit(m,sharp){const c=unitCache[Number(sharp)];if(c.has(m))return c.get(m);const val=unitRaw(m,sharp);c.set(m,val);return val;}
function unitRaw(m,sharp){
 if(sharp&&m<sharpUnit.length)return sharpUnit[m];
 let best=0;
 for(let e=0;e<=m*(m-1)/2;e++){
  const a=Math.floor(2*e/m),b=2*e-a*m;
  const forks=((m-b)*a*(a-1)+b*a*(a+1))/2;
  if(forks<=m*(m-1))best=e;
 }
 return best;
}
// --g7 uses the published seven-distance bound and the diameter-cover recurrence thereafter.
// --g8 uses the unrestricted eight-distance paper, frozen tree 78a847bf10c6e12b12b89091d19947b1f828e500.
const assumeEight=process.argv.includes("--g8"),extended=assumeEight||process.argv.includes("--g7");
const distinct=m=>m<=3?1:m<=5?2:m<=7?3:m<=9?4:m<=12?5:m<=13?6:extended?(m<=16?7:assumeEight&&m>19?9:8):7;

// Erdős–Fishburn's planar diameter cover implies g(k+1)<=2g(k)+1.
const g=assumeEight?[1,3,5,7,9,12,13,16,19]:extended?[1,3,5,7,9,12,13,16]:[1,3,5,7,9,12,13];
function fewMax(k){if(k<g.length)return g[k];let y=g.at(-1);for(let i=g.length;i<=k;i++)y=2*y+1;return y;}
function feasibleLocal(m,n,E,U,sharp){
 const otherEdges=E-m*(m-1)/2,otherBound=U-unit(m,sharp);
 const maxH=1+Math.floor((E-1)/(n+1));
 for(let k=distinct(m);k<=maxH;k++)for(let A=2;A<=m;A++){
  if(m-Math.ceil(A/2)>fewMax(k-1))continue;
  const outside=m-A,p=Math.max(0,k-(A+otherBound<=n?1:2));
  const available=outside*A+outside*(outside-1)/2+Math.min(otherEdges,p*otherBound);
  if(p*Math.max(0,n+1-A)<=available)return true;
 }
 return false;
}

const dump=process.argv[2]==="--profiles";
const first=dump?Number(process.argv[3]||3):3,last=dump?Number(process.argv[4]||45):45;
if(first<3||last>45||first>last)throw Error("profile range must lie in 3 through 45");
const results=[];
for(let t=first;t<=last;t++){
 const row={t,modes:[]};
 for(const sharp of [false,true]){
  const supports=Array.from({length:26},(_,s)=>({s,partitions:0,remaining:0,example:null}));
  function visit(shape,min,left){
   if(left){for(let e=min;e<=left;e++)visit([...shape,e+1],e,left-e);return;}
   if(shape.every(m=>m===2))return;
   const E=shape.reduce((z,m)=>z+m*(m-1)/2,0),U=shape.reduce((z,m)=>z+unit(m,sharp),0),d=distinct(Math.max(...shape));
   for(let s=Math.max(2,shape.length);s<=25;s++){
    const r=supports[s],n=s+t;r.partitions++;
    if(U<=n || E<1+(d-1)*(n+1) || shape.some(m=>m>=5&&m<=10&&m+U-unit(m,sharp)<=n))continue;
    if(shape.some(m=>m>=4&&Math.floor(3*m/2)+U-unit(m,sharp)<=n))continue;
    if(d>=2 && shape.reduce((sum,m)=>sum+Math.min(unit(m,sharp),Math.floor(3*m/2)),0)<=n)continue;
    const maximum=1+Math.floor((E-1)/(n+1));
    let possibleCount=false;
    for(let k=d;k<=maximum;k++){
     const reserve=shape.reduce((sum,m)=>sum+Math.max(0,m*(m-1)/2-(k-1)*unit(m,sharp),k===2&&m===5?5:k===3&&m===7?3:distinct(m)===k?1:0),0);
     const second=shape.reduce((sum,m)=>sum+Math.min(unit(m,sharp),Math.floor(3*m/2),k===2&&m===5?5:k===3&&m===7?7:Infinity),0);
     if(k>=2&&second<=n)continue;
     if(E>=reserve+(k-1)*(n+1)){possibleCount=true;break;}
    }
    if(!possibleCount || shape.some(m=>!feasibleLocal(m,n,E,U,sharp)))continue;
    r.remaining++;if(dump&&sharp)console.log("profile "+t+" "+s+" "+shape.join(","));if(!r.example)r.example=shape;
   }
  }
  visit([],1,t);
  const uncovered=supports.filter(r=>r.remaining);
  row.modes.push({sharpUnit:sharp,lastUnsettled:uncovered.length?uncovered.at(-1).s:0,
   unresolvedAt25:supports[25].remaining,exampleAt25:supports[25].example});
 }results.push(row);
}
console.log(JSON.stringify(results,null,2));
