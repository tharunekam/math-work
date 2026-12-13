const prior = {
  "scale": "1000000000000000000000000000000",
  "internalScale": "10000000000000000000000000000000000000000",
  "cases": 956,
  "incidences": 4385,
  "disjoint": 10610,
  "rows": [
    {
      "r": 4,
      "q": 7,
      "p": 1,
      "d": 4,
      "previous": "376894480186344926941876308147",
      "uniformLower": "384481699749746026428444548046",
      "uniformUpper": "384481699749746026428444548047",
      "lower": "455587418839791422466870171316",
      "upper": "455587418839791422466870171317",
      "gain": "78692938653446495524993863169",
      "classes": 3
    },
    {
      "r": 5,
      "q": 7,
      "p": 1,
      "d": 4,
      "previous": "448194682940103380038211384137",
      "uniformLower": "453183954671214168650110621200",
      "uniformUpper": "453183954671214168650110621201",
      "lower": "513954187450448772728843446804",
      "upper": "513954187450448772728843446805",
      "gain": "65759504510345392690632062667",
      "classes": 5
    },
    {
      "r": 6,
      "q": 9,
      "p": 1,
      "d": 2,
      "previous": "498990866873490872180325131266",
      "uniformLower": "503229874597339949742171505987",
      "uniformUpper": "503229874597339949742171505988",
      "lower": "545016163821310268611445838448",
      "upper": "545016163821310268611445838449",
      "gain": "46025296947819396431120707182",
      "classes": 8
    },
    {
      "r": 7,
      "q": 11,
      "p": 1,
      "d": 2,
      "previous": "538612326959733138074027861784",
      "uniformLower": "541954601537549847129914412664",
      "uniformUpper": "541954601537549847129914412665",
      "lower": "575770576448881330156572497033",
      "upper": "575770576448881330156572497034",
      "gain": "37158249489148192082544635249",
      "classes": 11
    },
    {
      "r": 8,
      "q": 13,
      "p": 1,
      "d": 2,
      "previous": "571505295000045503657360541081",
      "uniformLower": "574155632868063122839440076340",
      "uniformUpper": "574155632868063122839440076341",
      "lower": "601858711603482180690990725320",
      "upper": "601858711603482180690990725321",
      "gain": "30353416603436677033630184239",
      "classes": 15
    },
    {
      "r": 10,
      "q": 17,
      "p": 1,
      "d": 2,
      "previous": "623470615132976550040990218953",
      "uniformLower": "625216118379218582328326539899",
      "uniformUpper": "625216118379218582328326539900",
      "lower": "644398991746759496719193848000",
      "upper": "644398991746759496719193848001",
      "gain": "20928376613782946678203629047",
      "classes": 24
    },
    {
      "r": 12,
      "q": 22,
      "p": 1,
      "d": 2,
      "previous": "663157927873810127005297279934",
      "uniformLower": "664429010688942816822859188657",
      "uniformUpper": "664429010688942816822859188658",
      "lower": "677257272983443815758963768559",
      "upper": "677257272983443815758963768560",
      "gain": "14099345109633688753666488625",
      "classes": 35
    },
    {
      "r": 14,
      "q": 26,
      "p": 3,
      "d": 4,
      "previous": "694318924162810241709233821554",
      "uniformLower": "695235932250162713322986143469",
      "uniformUpper": "695235932250162713322986143470",
      "lower": "705923187268134071524531352611",
      "upper": "705923187268134071524531352612",
      "gain": "11604263105323829815297531057",
      "classes": 48
    },
    {
      "r": 16,
      "q": 31,
      "p": 3,
      "d": 4,
      "previous": "719770546209834431687359931432",
      "uniformLower": "720477810564537846072598331687",
      "uniformUpper": "720477810564537846072598331688",
      "lower": "729505433777763666287268152423",
      "upper": "729505433777763666287268152424",
      "gain": "9734887567929234599908220991",
      "classes": 63
    },
    {
      "r": 20,
      "q": 42,
      "p": 3,
      "d": 4,
      "previous": "758834058653708691240720005527",
      "uniformLower": "759289755556001718514761034818",
      "uniformUpper": "759289755556001718514761034819",
      "lower": "765922295893371234640101400520",
      "upper": "765922295893371234640101400521",
      "gain": "7088237239662543399381394993",
      "classes": 99
    },
    {
      "r": 24,
      "q": 52,
      "p": 3,
      "d": 4,
      "previous": "787505511918793306051221453373",
      "uniformLower": "787811261780949526619894707310",
      "uniformUpper": "787811261780949526619894707311",
      "lower": "793055813794491951419862107486",
      "upper": "793055813794491951419862107487",
      "gain": "5550301875698645368640654113",
      "classes": 143
    }
  ]
};
function replay(prior){
 const S=10n**80n,T=10n**50n,ratio=T/BigInt(prior.scale);
 function chooseRow(n){let a=[1n];for(let j=1;j<=n;j++)a.push(-a[j-1]*BigInt(n-j+1)/BigInt(j));return a}
 function integral(s,h,q,p,d,skipA=0,skipB=0){let D=p*d,A=D*(s-h)+d*d*(h-1),B=D*(s-h-1)+d*d*h,C=D*h+p*p*(s-h),z=new Map;let aa=chooseRow(h-skipA),bb=chooseRow(s-h-skipB),cc=chooseRow(q-s);for(let i=0;i<aa.length;i++)for(let j=0;j<bb.length;j++)for(let k=0;k<cc.length;k++){let e=i*A+j*B+k*C;if(e<0)throw Error("negative exponent");z.set(e,(z.get(e)||0n)+aa[i]*bb[j]*cc[k])}let lo=0n,hi=0n;for(let [e,c] of z){let n=c*BigInt(D)*S,b=BigInt(D+e),v=n/b,rem=n%b;lo+=v-(rem<0n?1n:0n);hi+=v+(rem>0n?1n:0n)}return [lo<0n?0n:lo,hi>S?S:hi]}
 function masses(r,q){let m=new Map([["0,0",1n]]);for(let n=0;n<r;n++){let next=new Map;function add(s,h,x){let k=s+","+h;next.set(k,(next.get(k)||0n)+x)}for(let [k,v] of m){let [s,h]=k.split(",").map(Number);if(s<q)add(s+1,h+1,v*BigInt(q-s));if(h)add(s,h-1,v*BigInt(h));if(s>h)add(s,h,v*BigInt(s-h))}m=next}if([...m.values()].reduce((a,b)=>a+b,0n)!==BigInt(q)**BigInt(r))throw Error("mass");return m}
 function affected(r,q){let Q=BigInt(q),R=BigInt(r);if(r===3)return q<3?[]:[{type:"1,1,1",s:3,h:3,skipA:3,skipB:0,m:Q*(Q-1n)*(Q-2n)}];let a=[{type:[r-2,2].join(","),s:2,h:0,skipA:0,skipB:r===4?2:1,m:Q*(Q-1n)*R*(R-1n)/(r===4?4n:2n)}];if(q>=3)a.push({type:[r-2,1,1].join(","),s:3,h:2,skipA:0,skipB:1,m:Q*(Q-1n)*(Q-2n)*R*(R-1n)/2n});return a}
 let cases=0,parentChecks=0,skipped=0,massChecks=0;function words(r,q,cb,a=[]){if(q===1){cb([...a,r]);return}for(let i=0;i<=r;i++)words(r-i,q-1,cb,[...a,i])}function type(a){return a.filter(x=>x>0).sort((x,y)=>y-x).join(",")}function fac(n){let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v}
 for(let r=3;r<=9;r++)for(let q=2;q<=6;q++){let affectedMap=new Map(affected(r,q).map(a=>[a.type,a])),actualMass=new Map;words(r,q,a=>{let t=type(a);if(!t.includes(",")||t===[r-1,1].join(","))return;cases++;let counts=[0,0,0];for(let i=0;i<q;i++){let b=a.slice();b[i]++;let pre=false;for(let j=0;j<q;j++)if(b[j]>0){let c=b.slice();c[j]--;if(type(c)===[r-1,1].join(","))pre=true}parentChecks++;if(pre){counts[a[i]===0?2:a[i]===1?0:1]++;skipped++}}let row=affectedMap.get(t);if(counts[0]!== (row?.skipA||0)||counts[1]!== (row?.skipB||0)||counts[2]!==0)throw Error("classification "+r+" "+a+" "+counts);if(row){let m=fac(r);for(let x of a)m/=fac(x);actualMass.set(t,(actualMass.get(t)||0n)+m)}});for(let row of affectedMap.values()){if(actualMass.get(row.type)!==row.m)throw Error("affected mass");massChecks++}}
 let rows=[];for(let row of prior.rows){let {r,q,p,d}=row,lo=0n,hi=0n;for(let [key,m] of masses(r,q)){let [s,h]=key.split(",").map(Number);if(s<2||(s===2&&h===1))continue;let [a,b]=integral(s,h,q,p,d);lo+=m*a;hi+=m*b}let den=(BigInt(q)**BigInt(r)-BigInt(q))*(S/T),oldlo=lo/den,oldhi=(hi+den-1n)/den;if(oldlo/ratio!==BigInt(row.lower)||(oldhi+ratio-1n)/ratio!==BigInt(row.upper))throw Error("prior mismatch "+r);let gains=[];for(let a of affected(r,q)){let before=integral(a.s,a.h,q,p,d),after=integral(a.s,a.h,q,p,d,a.skipA,a.skipB);let gl=after[0]-before[1],gh=after[1]-before[0];if(gl<=0n)throw Error("nonpositive gain");lo+=a.m*gl;hi+=a.m*gh;gains.push({...a,m:String(a.m),gainFloor:String(a.m*gl/den)})}let lower=lo/den,upper=(hi+den-1n)/den;if(lower<=oldhi)throw Error("no strict gain "+r);rows.push({r,q,p,d,previous:String(oldlo),previousUpper:String(oldhi),lower:String(lower),upper:String(upper),gain:String(lower-oldlo),improvedAt30Digits:lower/ratio>BigInt(row.lower),gains})}
 return {scale:String(T),internalScale:String(S),cases,parentChecks,skipped,massChecks,rows}
}
console.log(JSON.stringify(replay(prior),null,2));
