// Replay: node at-least-two-exceptional.mjs dyadic-12288-primitive-parts.json normalized-dyadic.json exceptional-periods-refined.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
const PROOFS={
  "10559": [
    [
      "5279",
      1,
      "2"
    ]
  ],
  "13001": [
    [
      "13",
      1,
      "2"
    ],
    [
      "5",
      3,
      "2"
    ]
  ],
  "14503": [
    [
      "2417",
      1,
      "2"
    ]
  ],
  "15359": [
    [
      "1097",
      1,
      "2"
    ]
  ],
  "19919": [
    [
      "433",
      1,
      "2"
    ]
  ],
  "20641": [
    [
      "43",
      1,
      "2"
    ],
    [
      "5",
      1,
      "2"
    ]
  ],
  "20981": [
    [
      "1049",
      1,
      "2"
    ]
  ],
  "39839": [
    [
      "19919",
      1,
      "2"
    ]
  ],
  "42257": [
    [
      "139",
      1,
      "2"
    ],
    [
      "19",
      1,
      "2"
    ]
  ],
  "54751": [
    [
      "73",
      1,
      "2"
    ],
    [
      "5",
      3,
      "2"
    ]
  ],
  "55673": [
    [
      "6959",
      1,
      "2"
    ]
  ],
  "58193": [
    [
      "3637",
      1,
      "2"
    ]
  ],
  "84659": [
    [
      "6047",
      1,
      "2"
    ]
  ],
  "86729": [
    [
      "293",
      1,
      "2"
    ],
    [
      "37",
      1,
      "2"
    ]
  ],
  "95063": [
    [
      "149",
      1,
      "2"
    ],
    [
      "29",
      1,
      "2"
    ]
  ],
  "97987": [
    [
      "2333",
      1,
      "2"
    ]
  ],
  "103681": [
    [
      "5",
      1,
      "2"
    ],
    [
      "3",
      4,
      "2"
    ]
  ],
  "105503": [
    [
      "107",
      1,
      "2"
    ],
    [
      "29",
      1,
      "2"
    ]
  ],
  "109441": [
    [
      "19",
      1,
      "2"
    ],
    [
      "5",
      1,
      "3"
    ],
    [
      "3",
      2,
      "2"
    ]
  ],
  "111347": [
    [
      "55673",
      1,
      "2"
    ]
  ],
  "116387": [
    [
      "58193",
      1,
      "2"
    ]
  ],
  "161999": [
    [
      "757",
      1,
      "2"
    ]
  ],
  "273269": [
    [
      "1289",
      1,
      "2"
    ]
  ],
  "313009": [
    [
      "6521",
      1,
      "2"
    ]
  ],
  "315593": [
    [
      "383",
      1,
      "2"
    ],
    [
      "103",
      1,
      "2"
    ]
  ],
  "378127": [
    [
      "3001",
      1,
      "2"
    ]
  ],
  "515041": [
    [
      "37",
      1,
      "2"
    ],
    [
      "29",
      1,
      "2"
    ]
  ],
  "534439": [
    [
      "3299",
      1,
      "2"
    ]
  ],
  "564533": [
    [
      "1319",
      1,
      "2"
    ]
  ],
  "631187": [
    [
      "315593",
      1,
      "2"
    ]
  ],
  "1195171": [
    [
      "39839",
      1,
      "2"
    ]
  ],
  "1252037": [
    [
      "313009",
      1,
      "2"
    ]
  ],
  "1523651": [
    [
      "983",
      1,
      "2"
    ],
    [
      "31",
      1,
      "2"
    ]
  ],
  "3376097": [
    [
      "105503",
      1,
      "2"
    ]
  ],
  "8034619": [
    [
      "13001",
      1,
      "2"
    ]
  ],
  "8490913": [
    [
      "367",
      1,
      "2"
    ],
    [
      "241",
      1,
      "2"
    ]
  ],
  "11128427": [
    [
      "8521",
      1,
      "2"
    ]
  ],
  "11934847": [
    [
      "109",
      1,
      "2"
    ],
    [
      "79",
      1,
      "2"
    ]
  ],
  "11951711": [
    [
      "1195171",
      1,
      "2"
    ]
  ],
  "18283813": [
    [
      "1523651",
      1,
      "2"
    ]
  ],
  "26470487": [
    [
      "1051",
      1,
      "2"
    ],
    [
      "257",
      1,
      "2"
    ]
  ],
  "48202909": [
    [
      "1601",
      1,
      "2"
    ],
    [
      "193",
      1,
      "2"
    ]
  ],
  "48968441": [
    [
      "5393",
      1,
      "2"
    ],
    [
      "227",
      1,
      "2"
    ]
  ],
  "65740583": [
    [
      "86729",
      1,
      "2"
    ]
  ],
  "89389381": [
    [
      "15359",
      1,
      "2"
    ]
  ],
  "103606799": [
    [
      "378127",
      1,
      "2"
    ]
  ],
  "141807529": [
    [
      "233",
      1,
      "2"
    ],
    [
      "107",
      1,
      "2"
    ]
  ],
  "156209551": [
    [
      "401",
      1,
      "2"
    ],
    [
      "53",
      1,
      "2"
    ]
  ],
  "200963183": [
    [
      "95063",
      1,
      "2"
    ]
  ],
  "313237831": [
    [
      "5003",
      1,
      "2"
    ],
    [
      "2087",
      1,
      "2"
    ]
  ],
  "617934403": [
    [
      "1033",
      1,
      "2"
    ],
    [
      "199",
      1,
      "2"
    ]
  ],
  "841098809": [
    [
      "161999",
      1,
      "2"
    ]
  ],
  "884763263": [
    [
      "111347",
      1,
      "2"
    ]
  ],
  "1769526527": [
    [
      "884763263",
      1,
      "2"
    ]
  ],
  "3047196517": [
    [
      "20981",
      1,
      "2"
    ],
    [
      "19",
      1,
      "2"
    ]
  ],
  "73327699969": [
    [
      "11934847",
      1,
      "2"
    ]
  ],
  "12592040960827": [
    [
      "8490913",
      1,
      "2"
    ]
  ],
  "37999510217": [
    [
      "48968441",
      1,
      "2"
    ]
  ],
  "125960894984050328038716298487435392001": [
    [
      "12592040960827",
      1,
      "2"
    ],
    [
      "37999510217",
      1,
      "2"
    ]
  ],
  "4621918297657112267161": [
    [
      "26470487",
      1,
      "2"
    ],
    [
      "3376097",
      1,
      "2"
    ]
  ],
  "74374487830388825730162393840383": [
    [
      "4621918297657112267161",
      1,
      "2"
    ]
  ],
  "109699074613": [
    [
      "3047196517",
      1,
      "2"
    ]
  ],
  "25314816652143559": [
    [
      "109699074613",
      1,
      "2"
    ]
  ],
  "455666699738584063": [
    [
      "25314816652143559",
      1,
      "2"
    ]
  ],
  "28355026768249": [
    [
      "89389381",
      1,
      "2"
    ]
  ],
  "1019850606646830767915009": [
    [
      "28355026768249",
      1,
      "2"
    ]
  ],
  "96209816831": [
    [
      "273269",
      1,
      "2"
    ],
    [
      "109",
      1,
      "2"
    ]
  ],
  "192419633663": [
    [
      "96209816831",
      1,
      "2"
    ]
  ],
  "3507340064659": [
    [
      "48202909",
      1,
      "2"
    ]
  ],
  "309818437372137329312069": [
    [
      "3507340064659",
      1,
      "2"
    ]
  ],
  "1550062722731": [
    [
      "631187",
      1,
      "2"
    ],
    [
      "1019",
      1,
      "2"
    ]
  ],
  "513626870039": [
    [
      "141807529",
      1,
      "2"
    ]
  ],
  "18316285667427002864335402249180573082475347026203540887076733748125672563631": [
    [
      "309818437372137329312069",
      1,
      "2"
    ],
    [
      "1550062722731",
      1,
      "2"
    ],
    [
      "513626870039",
      1,
      "2"
    ]
  ],
  "260850953670702126641628144218597843056427843281352119936811457220827426196135100642146995717121": [
    [
      "18316285667427002864335402249180573082475347026203540887076733748125672563631",
      1,
      "2"
    ]
  ],
  "144956516891": [
    [
      "116387",
      1,
      "2"
    ],
    [
      "463",
      1,
      "2"
    ]
  ],
  "289913033783": [
    [
      "144956516891",
      1,
      "2"
    ]
  ],
  "579826067567": [
    [
      "289913033783",
      1,
      "2"
    ]
  ],
  "85386449571091580927": [
    [
      "579826067567",
      1,
      "2"
    ]
  ],
  "3099708212483": [
    [
      "103606799",
      1,
      "2"
    ]
  ],
  "2359309429082740633601": [
    [
      "3099708212483",
      1,
      "2"
    ]
  ],
  "121293904579583": [
    [
      "156209551",
      1,
      "2"
    ]
  ],
  "233860158486529": [
    [
      "1252037",
      1,
      "2"
    ],
    [
      "101",
      1,
      "2"
    ]
  ],
  "232361956974341": [
    [
      "841098809",
      1,
      "2"
    ]
  ],
  "464723913948683": [
    [
      "232361956974341",
      1,
      "2"
    ]
  ],
  "13886785053860962490729330689": [
    [
      "464723913948683",
      1,
      "2"
    ]
  ],
  "46272260141": [
    [
      "54751",
      1,
      "2"
    ],
    [
      "42257",
      1,
      "2"
    ]
  ],
  "220583584813344736136559192649729": [
    [
      "46272260141",
      1,
      "2"
    ],
    [
      "313237831",
      1,
      "2"
    ]
  ],
  "53858867453": [
    [
      "515041",
      1,
      "2"
    ]
  ],
  "7415212837": [
    [
      "617934403",
      1,
      "2"
    ]
  ],
  "477507257642442733957": [
    [
      "7415212837",
      1,
      "2"
    ],
    [
      "534439",
      1,
      "2"
    ]
  ],
  "10045901211945615185770822340063765796721091525356133475714047": [
    [
      "51261398001498235407609286640389877211880614394542814229",
      1,
      "2"
    ]
  ],
  "10749957121": [
    [
      "23",
      2,
      "2"
    ],
    [
      "7",
      2,
      "2"
    ],
    [
      "5",
      1,
      "2"
    ]
  ],
  "10783342081": [
    [
      "23",
      1,
      "2"
    ],
    [
      "19",
      1,
      "2"
    ],
    [
      "17",
      1,
      "2"
    ],
    [
      "7",
      1,
      "2"
    ],
    [
      "5",
      1,
      "7"
    ]
  ],
  "177962167367": [
    [
      "10559",
      1,
      "2"
    ],
    [
      "4073",
      1,
      "2"
    ]
  ],
  "23735900452321": [
    [
      "2207",
      1,
      "2"
    ],
    [
      "47",
      2,
      "2"
    ]
  ],
  "13373763765986881": [
    [
      "18283813",
      1,
      "2"
    ],
    [
      "84659",
      1,
      "2"
    ]
  ]
};
const DY_HINTS={
  "1024": [
    "73327699969",
    "125960894984050328038716298487435392001"
  ],
  "1536": [
    "1769526527",
    "74374487830388825730162393840383"
  ],
  "2048": [
    "455666699738584063",
    "1019850606646830767915009",
    "10045901211945615185770822340063765796721091525356133475714047"
  ],
  "3072": [
    "192419633663",
    "260850953670702126641628144218597843056427843281352119936811457220827426196135100642146995717121"
  ],
  "4096": [
    "85386449571091580927",
    "2359309429082740633601"
  ],
  "6144": [
    "121293904579583",
    "233860158486529",
    "13886785053860962490729330689"
  ],
  "12288": [
    "220583584813344736136559192649729"
  ]
};
const LUCAS_CERT={"n":"51261398001498235407609286640389877211880614394542814229","a":"4","f":[["3",1],["5",1],["7",2],["564533",1],["11951711",1],["200963183",1],["53858867453",1],["477507257642442733957",1]]};
const EXACT_FACTOR_LISTS={
  "12": [
    [
      "2",
      "4"
    ],
    [
      "3",
      "3"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "107"
    ]
  ],
  "15": [
    [
      "2",
      "2"
    ],
    [
      "11"
    ],
    [
      "19"
    ],
    [
      "31"
    ],
    [
      "181"
    ],
    [
      "541"
    ]
  ],
  "20": [
    [
      "2",
      "4"
    ],
    [
      "3",
      "2"
    ],
    [
      "5"
    ],
    [
      "11"
    ],
    [
      "31"
    ],
    [
      "41"
    ],
    [
      "61"
    ],
    [
      "2521"
    ]
  ],
  "24": [
    [
      "2",
      "5"
    ],
    [
      "3",
      "3"
    ],
    [
      "7"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "23"
    ],
    [
      "107"
    ],
    [
      "103681"
    ]
  ],
  "28": [
    [
      "2",
      "4"
    ],
    [
      "3",
      "2"
    ],
    [
      "13"
    ],
    [
      "29"
    ],
    [
      "83"
    ],
    [
      "211"
    ],
    [
      "281"
    ],
    [
      "421"
    ],
    [
      "1427"
    ]
  ],
  "30": [
    [
      "2",
      "3"
    ],
    [
      "5"
    ],
    [
      "11"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "31"
    ],
    [
      "61"
    ],
    [
      "181"
    ],
    [
      "541"
    ],
    [
      "109441"
    ]
  ],
  "36": [
    [
      "2",
      "4"
    ],
    [
      "3",
      "4"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "53"
    ],
    [
      "107"
    ],
    [
      "109"
    ],
    [
      "5779"
    ],
    [
      "11128427"
    ]
  ],
  "40": [
    [
      "2",
      "5"
    ],
    [
      "3",
      "2"
    ],
    [
      "5"
    ],
    [
      "7"
    ],
    [
      "11"
    ],
    [
      "23"
    ],
    [
      "31"
    ],
    [
      "41"
    ],
    [
      "61"
    ],
    [
      "241"
    ],
    [
      "2161"
    ],
    [
      "2521"
    ],
    [
      "20641"
    ]
  ],
  "48": [
    [
      "2",
      "6"
    ],
    [
      "3",
      "3"
    ],
    [
      "7"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "23"
    ],
    [
      "47"
    ],
    [
      "107"
    ],
    [
      "1103"
    ],
    [
      "103681"
    ],
    [
      "10749957121"
    ]
  ],
  "56": [
    [
      "2",
      "5"
    ],
    [
      "3",
      "2"
    ],
    [
      "7",
      "2"
    ],
    [
      "13"
    ],
    [
      "23"
    ],
    [
      "29"
    ],
    [
      "83"
    ],
    [
      "167"
    ],
    [
      "211"
    ],
    [
      "281"
    ],
    [
      "421"
    ],
    [
      "1427"
    ],
    [
      "14503"
    ],
    [
      "65740583"
    ]
  ],
  "60": [
    [
      "2",
      "4"
    ],
    [
      "3",
      "3"
    ],
    [
      "5"
    ],
    [
      "11"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "31"
    ],
    [
      "41"
    ],
    [
      "61"
    ],
    [
      "107"
    ],
    [
      "181"
    ],
    [
      "541"
    ],
    [
      "2521"
    ],
    [
      "109441"
    ],
    [
      "10783342081"
    ]
  ],
  "72": [
    [
      "2",
      "5"
    ],
    [
      "3",
      "4"
    ],
    [
      "7"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "23"
    ],
    [
      "53"
    ],
    [
      "107"
    ],
    [
      "109"
    ],
    [
      "5779"
    ],
    [
      "6263"
    ],
    [
      "103681"
    ],
    [
      "11128427"
    ],
    [
      "177962167367"
    ]
  ],
  "80": [
    [
      "2",
      "6"
    ],
    [
      "3",
      "2"
    ],
    [
      "5"
    ],
    [
      "7"
    ],
    [
      "11"
    ],
    [
      "23"
    ],
    [
      "31"
    ],
    [
      "41"
    ],
    [
      "47"
    ],
    [
      "61"
    ],
    [
      "241"
    ],
    [
      "1103"
    ],
    [
      "1601"
    ],
    [
      "2161"
    ],
    [
      "2521"
    ],
    [
      "3041"
    ],
    [
      "20641"
    ],
    [
      "23735900452321"
    ]
  ],
  "120": [
    [
      "2",
      "5"
    ],
    [
      "3",
      "3"
    ],
    [
      "5"
    ],
    [
      "7"
    ],
    [
      "11"
    ],
    [
      "17"
    ],
    [
      "19"
    ],
    [
      "23"
    ],
    [
      "31"
    ],
    [
      "41"
    ],
    [
      "61"
    ],
    [
      "107"
    ],
    [
      "181"
    ],
    [
      "241"
    ],
    [
      "541"
    ],
    [
      "2161"
    ],
    [
      "2521"
    ],
    [
      "8641"
    ],
    [
      "20641"
    ],
    [
      "103681"
    ],
    [
      "109441"
    ],
    [
      "10783342081"
    ],
    [
      "13373763765986881"
    ]
  ]
};
const TERNARY_REPRICES=[[1458,"67234945243909760461"],[1458,"64642456533364216165903625998192510598323380531684784427098565775883411861"],[2916,"112449868882584427122497"],[2916,"9609296992394725016206404165562861"]];

const S=1n<<72n;
const ceil=(a,b)=>(a+b-1n)/b;
function check(ok,msg){if(!ok)throw Error(msg)}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(a,b,n){let z=1n;for(;b;b/=2n,a=a*a%n)if(b%2n)z=z*a%n;return z}
function prime(n,proven){
 if(n<10000n){check(n>=2n,'bad small');for(let i=2n;i*i<=n;i++)check(n%i!==0n,'composite small');return}
 if(proven.has(String(n)))return;
 const rows=PROOFS[String(n)];check(!!rows,'missing certificate');
 let F=1n;const qs=new Set;
 for(const [q,k,base] of rows){
  check(!qs.has(q)&&Number.isSafeInteger(k)&&k>0,'bad exponent');qs.add(q);
  const r=BigInt(q),a=BigInt(base);check(r<n,'nondecreasing descent');prime(r,proven);
  F*=r**BigInt(k);check((n-1n)%F===0n,'not a divisor');
  check(pow(a,n-1n,n)===1n&&gcd(pow(a,(n-1n)/r,n)+n-1n,n)===1n,'Pocklington');
 }
 check(F*F>n,'insufficient Pocklington coverage');proven.add(String(n));
}
function cost(Q,p){
 let a=0n,b=16n*S;while(a+1n<b){const c=(a+b)/2n;if(c**3n*Q**4n>=864n*S**3n)b=c;else a=c}
 const s=ceil(48n*S,p),m=s>b?s:b,lin=ceil(2n*S,Q);return m<lin?m:lin;
}
function fib(n){let a=0n,b=1n;while(n-->0)[a,b]=[b,a+b];return a}
function count(rem,B){let n=0;while(rem>=B){n++;rem/=B}return n}
function peak(Q,p){
 const f=[0n,1n];for(let i=2;i<=12*Q;i++)f.push((f[i-1]+f[i-2])%p);
 const peaks=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  const ys=Array.from({length:Q},(_,k)=>f[2*g+12*k]**2n%p),hist=new Map;let m=0;
  for(let i=0;i<Q;i++)for(const y of ys){const z=(f[2*h+12*i]+y)%p,c=(hist.get(z)||0)+1;hist.set(z,c);if(c>m)m=c}
  peaks.push(m)
 }return peaks;
}


function lucasRing(a,e,n){const mod=x=>(x%n+n)%n;function mul(X,Y){const [u,v]=X,[s,t]=Y;return [mod(u*s-v*t),mod(u*t+v*s+a*v*t)]}let r=[1n,0n],b=[0n,1n];for(;e;e/=2n,b=mul(b,b))if(e%2n)r=mul(r,b);return r};function lucasNorm(a,row,n){const x=(row[0]-1n+n)%n,y=row[1];return (x*x+a*x*y+y*y)%n}

function dyCap(D,p) {
 const N=BigInt(D&-D),m=BigInt(D)/N,h=m*N/2n,S=1n<<60n;
 let a=0n,b=16n*S;while(a+1n<b){const c=(a+b)/2n;if(c**3n*h**4n>=3456n*S**3n)b=c;else a=c}
 const x=ceil(48n*S,p),g=x>b?x:b,t=ceil((m===3n?9n:4n)*g,4n),r=ceil((m===3n?3n:4n)*S,N);return t<r?t:r;
}
function histogramBound(N,p,phases,prefix,step,count,bits=17){
 const f=[0n,1n];for(let i=2;i<=prefix;i++)f.push((f[i-1]+f[i-2])%p);
 const size=2**bits,mask=size-1,mb=BigInt(mask),xi=[],yi=[];
 function low(i,arr,square){if(!arr[i]){arr[i]=new Uint32Array(count);for(let k=0;k<count;k++){
 const z=f[i+step*k],v=square?(z*z)%p:z;arr[i][k]=Number(v&mb)
 }}return arr[i]}
 const shift=Number(p&mb),maxima=[];
 for(const ph of phases){const hist=new Uint32Array(size);for(const [a,b] of ph){
 const xx=low(a,xi,false),yy=low(b,yi,true);for(const x of xx)for(const y of yy)hist[(x+y)&mask]++
 }let best=0;for(let i=0;i<size;i++){const r=hist[i]+hist[(i+shift)&mask];if(r>best)best=r}maxima.push(best)}
 return maxima;
}
const dyPhases=[[[0,2],[2,0],[0,4],[4,0]],[[2,2],[2,4],[4,2],[4,4]]];
function refineDy(table,cert){
 const S=1n<<60n,base=[47276155275429431n,47482863461451319n],out=[];
 for(const r of table.rows){if(!r.unresolved_prime_count_at_most)continue;
 const D=r.d,N=D&-D,B=BigInt(r.prime_lower_bound);let rem=BigInt(r.unresolved),fresh=[0n,0n];const details=[];
 for(const s of DY_HINTS[D]){
 const n=BigInt(s);if(rem%n!==0n)throw Error('false dyadic factor');while(rem%n===0n)rem/=n;
 if(PROOFS[s]){prime(n,cert);
 const peaks=histogramBound(N,n,dyPhases,3*N,6,N/2),a=dyCap(D,n);
 const c=peaks.map(k=>{const v=ceil(BigInt(k)*S,BigInt(N*N));return v<a?v:a});
 details.push({s,certified:true,peaks,cost:c.map(String)});fresh=fresh.map((v,i)=>v+c[i]);
 }else{const quota=count(n,B);details.push({s,certified:false,quota});fresh=fresh.map(v=>v+BigInt(quota)*dyCap(D,B))}
 }
 const tail=count(rem,B);fresh=fresh.map(v=>v+BigInt(tail)*dyCap(D,B));const old=BigInt(r.unresolved_prime_count_at_most)*dyCap(D,B);
 const saved=fresh.map(v=>old>v?old-v:0n);for(let i=0;i<2;i++)base[i]+=saved[i];out.push({D,details,tail,saved:saved.map(String)})
 }
 return {den:String(S),saved_rows:out,survive:base.map(String)};
}


function rescreen(j,m,bits){
 const N=2**j,D=N*m,upper=2**bits,small=[];
 for(let a=3;a<=2000;a+=2){let pr=true;for(const f of small){if(f*f>a)break;if(a%f===0){pr=false;break}}if(pr)small.push(a)}
 let a=0n,b=1n;for(let i=0;i<N/4;i++)[a,b]=[b,a+b];const L=2n*b-a;
 let rem=m===1?L:L*L-3n;const saved=rem;const seq=[];
 for(const start of [D+1,D/2-1]){
 const last=Math.floor((upper-start)/D),blocked=new Uint8Array(last+1);
 for(const f of small)if(D%f!==0){let k=0;while((start%f+(D%f)*k)%f!==0)k++;for(;k<=last;k+=f)blocked[k]=1}
 const accepted=[];let tests=0;
 for(let k=0;k<=last;k++){if(blocked[k])continue;const p=start+k*D,split=p%5===1||p%5===4;if((start===D+1)!==split)continue;tests++;
 if(saved%BigInt(p)===0n)accepted.push(String(p))}
 seq.push({start,last,tests,accepted});
 }
 // Repeated or composite survivors are harmless. Charging each candidate covers all true primes in the scan.
 const candidates=[...new Set(seq.flatMap(s=>s.accepted))];
 // To bound distinct primes above threshold, only remove factors composed of primes at or below it.
 for(const s of candidates){const p=BigInt(s);while(rem%p===0n)rem/=p}
 const B=BigInt(upper+1),quota=count(rem,B);
 return {j,m,D,bits,seq,candidates,quota,remDigits:String(rem).length};
}

function pop(mask){let n=0;while(mask){n++;mask&=mask-1n}return n}
function maxBinaryBox(rows,U,V,mu,mv){
 const vm=(1n<<BigInt(V))-1n, memo=new Map;
 function supported(mask){
  if(memo.has(mask))return memo.get(mask);
  let ok=false;
  if(mu*mv>pop(mask))ok=false;
  else if(U===1||V===1)ok=true;
  else{
   const lines=[];for(let j=0;j<U;j++){const s=(mask>>BigInt(j*V))&vm;if(pop(s)>=mv)lines.push(s)}
   function select(start,left,m){if(!left)return true;for(let j=start;j+left<=lines.length;j++){const next=m&lines[j];if(pop(next)>=mv&&select(j+1,left-1,next))return true}return false}
   ok=select(0,mu,vm)
  }
  memo.set(mask,ok);return ok
 }
 const cnt=new Map;for(const m of rows)if(m&&supported(m))cnt.set(m,(cnt.get(m)||0)+1);
 const r=[...cnt.entries()].sort((a,b)=>b[1]-a[1]),tail=[0];for(let i=r.length-1;i>=0;i--)tail.unshift(tail[0]+r[i][1]);
 let best=0;
 function extend(k,c,m){if(c>best)best=c;for(let i=k;i<r.length;i++){if(c+tail[i]<=best)break;const n=m&r[i][0];if(supported(n))extend(i+1,c+r[i][1],n)}}
 extend(0,0,(1n<<BigInt(U*V))-1n);return best;
}
function projected(p,T,d,base){
 const P=BigInt(p),O=T/Number(gcd(BigInt(T),12n)),B=O&-O,os=[];let rest=O/B;
 for(const q of [3,5,7]){let e=1;while(rest%q===0){e*=q;rest/=q}if(e>1)os.push([q,e])}
 if(rest!==1||os.length>2)throw Error('unexpected dimension');
 const [q1,u]=os[0]??[1,1],[q2,v]=os[1]??[1,1],U=u*u,V=v*v,fb=[0n,1n];for(let j=2;j<12*O;j++)fb.push((fb[j-1]+fb[j-2])%P);
 const maxes=[new Map,new Map], seen=[0,0], per=[];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(h%3===0&&g%3===0)continue;
  const par=(h%3&&g%3)?1:0;seen[par]++;
  function mincoord(q,Q){if(q===1)return 1;const info=base[q];const extra=BigInt(info.grid[h*6+g][0]-info.min)*S/BigInt(info.den);
  return Number(ceil((BigInt(info.survive)+extra)*BigInt(Q*Q),S))}
  const mu=mincoord(q1,u),mv=mincoord(q2,v),groups=new Map,ys=Array.from({length:O},(_,k)=>fb[2*g+12*k]**2n%P);
  for(let i=0;i<O;i++){const x=fb[2*h+12*i];for(let k=0;k<O;k++){
   const r=(x+ys[k])%P,b=(i%B)*B+k%B,iu=(i%u)*u+k%u,iv=(i%v)*v+k%v;
   let row=groups.get(r);if(!row){row=Array(B*B).fill(0n);groups.set(r,row)}
   row[b]|=1n<<BigInt(iu*V+iv)
  }}
  let hi=0;for(const [r,rows] of groups){const m=maxBinaryBox(rows,U,V,mu,mv);if(m){maxes[par].set(r,(maxes[par].get(r)||0)+m);hi=Math.max(hi,m)}}
  per.push([h,g,par,mu,mv,hi]);
 }
 if(seen[0]!==16||seen[1]!==16)throw Error('phase count');
 const totals=maxes.map((m,par)=>{const top=[...m.entries()].sort((a,b)=>b[1]-a[1]);return {high:top[0]?.[1]??0,residue:String(top[0]?.[0]??-1),unresolved:top.filter(([r,n])=>BigInt(n)*(1n<<60n)>=BigInt(16*B*B)*BigInt(base[2][par])).map(([r,n])=>[String(r),n])}});
 return {p:String(p),T,d,O,B,den:16*B*B,per,totals};
}

function admitLucasCertificate(r,proven){
 const n=BigInt(r.n),a=BigInt(r.a);check(n%2n===1n&&gcd(a*a-4n,n)===1n,'quadratic discriminant');
 const full=lucasRing(a,n+1n,n);check(full[0]===1n&&full[1]===0n,'quadratic identity');
 let F=1n;const qs=new Set;
 for(const [s,k] of r.f){const q=BigInt(s);check(!qs.has(s)&&k>0&&Number.isSafeInteger(k),'duplicate quadratic divisor');
 qs.add(s);prime(q,proven);F*=q**BigInt(k);check((n+1n)%F===0n,'quadratic order divisor');
 const power=lucasRing(a,(n+1n)/q,n);check(gcd(n,lucasNorm(a,power,n))===1n,'quadratic unit witness')
 }
 check((F-1n)**2n>n,'quadratic factor too small');proven.add(String(n));return {n:String(n),trace:String(a),F:String(F)};
}
function factoredOrders(proven){
 const out=[];
 const value=d=>{let a=0n,b=1n;for(let i=0;i<6*d;i++)[a,b]=[b,a+b];return gcd(a,b-1n)};
 for(const [ds,list] of Object.entries(EXACT_FACTOR_LISTS)){
 const d=Number(ds),exact=[];let product=1n;
 for(const [s,e] of list){const p=BigInt(s);prime(p,proven);product*=p**BigInt(e??1);
 let a=1n,b=1n,t=1;for(;t<=6*d;t++){if(a===0n&&b===1n)break;[a,b]=[b,(a+b)%p]}check(t<=6*d,'no period');
 if(Number(BigInt(t)/gcd(BigInt(t),6n))===d)exact.push([s,t])
 }check(product===value(d),'complete factorization');out.push({d,exact});
 }return out;
}
function geometry(ds,base){
 const A=BigInt(base[2][0])<BigInt(base[2][1])?BigInt(base[2][0]):BigInt(base[2][1]),Z=1n<<60n;
 return ds.map(d=>{let n=d,a=0;while(n%2===0){a++;n/=2}const sizes=[];
 if(a>=2){const h=2**(a-1);sizes.push([2,Number(ceil(A*BigInt(h*h/2),Z))])}
 for(const p of [3,5,7]){let q=1;while(n%p===0){n/=p;q*=p}if(q>1)sizes.push([p,Number(ceil(BigInt(base[p].survive)*BigInt(q*q),S))])}
 check(n===1,'unexpected factor');
 for(let mask=1;mask<(1<<sizes.length)-1;mask++){let u=1,v=1,bin=false;for(let j=0;j<sizes.length;j++){if(mask>>j&1){u*=sizes[j][1];bin||=sizes[j][0]===2}else v*=sizes[j][1]}
 if((bin?u>2:u>1)&&v>4)return {d,sizes,removed:{mask,u,v}}}
 return {d,sizes,removed:null}
 });
}
function run(dy,oldDy,red,tern,combined){
 const proven=new Set,lucas=admitLucasCertificate(LUCAS_CERT,proven);
 const dyadic=refineDy(dy,proven),rescans=[];const dyfinal=dyadic.survive.map(BigInt);
 for(const j of [13,14,15])for(const m of [1,3]){
 const row=rescreen(j,m,36),old=oldDy.intermediate_layers.find(x=>x.j===j&&x.m===m);
 const revised=BigInt(row.quota)*dyCap(row.D,2n**36n+1n)+row.candidates.reduce((s,p)=>s+dyCap(row.D,BigInt(p)),0n);
 const delta=BigInt(old.units)-revised;check(delta>=0n,'sieve regression');
 for(let k=0;k<2;k++)dyfinal[k]+=delta;rescans.push({...row,saving:String(delta)});
 }
 check(dyfinal[0]===148570814888488195n&&dyfinal[1]===148801162574507267n,'binary lower changed');
 const tr=red.ternary.rows,peaks=[];let t=BigInt(red.ternary.survive);
 for(const [d,s] of TERNARY_REPRICES){const old=tr.find(x=>x.D===d).details.find(x=>x.piece===s);
 check(old.certified&&BigInt(old.charge)===cost(243n,BigInt(s)),'old ternary bound absent');
 const grid=peak(243,BigInt(s)),value=ceil(BigInt(Math.max(...grid))*S,243n**2n);
 t+=BigInt(old.charge)-value;peaks.push({d,s,grid,value:String(value)});
 }
 check(t===532332725384143046968n,'ternary lower changed');
 const small=q=>combined.joint.find(x=>x.q===q),j5=small(5),j7=small(7);
 const base={2:dyfinal.map(String),3:{grid:tern.joint.cells,den:6561,min:tern.joint.lower,survive:String(t)},
 5:{grid:j5.cells,den:j5.den,min:j5.lower,survive:red.quinary.survive},
 7:{grid:j7.cells,den:j7.den,min:j7.lower,survive:combined.q57.find(x=>x.q===7).survive}};
 const geom=geometry(red.exceptional,base),explicit=factoredOrders(proven);
 const missing=geom.filter(x=>!x.removed).map(x=>x.d);check(missing.every(d=>explicit.some(x=>x.d===d)),'missing finite order');
 const grids=[];for(const {d,exact} of explicit)for(const [p,T] of exact){
 const item=projected(p,T,d,base);check(item.totals.every(y=>y.unresolved.length===0),'surviving candidate');grids.push(item)
 }
 return {lucas,verified_pocklington_and_quadratic_nodes:proven.size,dyadic,rescans,dyadic_survival:dyfinal.map(String),ternary_reprices:peaks,ternary_survival:String(t),geometry:geom,finite_orders:missing,checked_factorizations:explicit,finite_grid_checks:grids};
}
const inputs=process.argv.slice(2).map(p=>JSON.parse(readFileSync(p,'utf8')));console.log(JSON.stringify(run(...inputs),null,2));
