import assert from 'node:assert/strict';
const templates=[{"r":1,"small":{"1":0,"2":1,"3":3,"4":7,"5":15,"6":31,"7":63,"8":127,"9":255,"10":511,"11":1023,"12":2047,"13":4095,"14":8191,"15":16383,"16":32767,"17":65535,"18":131071},"tail":{"7":63,"8":127,"9":255,"10":511,"11":1023,"12":2047}},{"r":2,"small":{"1":3,"2":0,"3":8,"4":28,"5":4,"6":68,"7":228,"8":36,"9":548,"10":1828,"11":292,"12":4388,"13":14628,"14":2340,"15":35108,"16":117028,"17":18724,"18":280868},"tail":{"7":228,"8":36,"9":548,"10":1828,"11":292,"12":4388}},{"r":3,"small":{"1":4,"2":0,"3":7,"4":19,"5":3,"6":61,"7":67,"8":29,"9":493,"10":541,"11":237,"12":3949,"13":4333,"14":1901,"15":31597,"16":34669,"17":15213,"18":252781},"tail":{"7":67,"8":29,"9":493,"10":541,"11":237,"12":3949}},{"r":4,"small":{"1":3,"2":0,"3":28,"5":56,"6":136,"7":232,"8":8,"9":152,"10":920,"11":1032,"12":8088,"13":3992,"14":552,"15":9768,"16":58920,"17":66088,"18":517672},"tail":{"7":232,"8":8,"9":152,"10":920,"11":1032,"12":8088}},{"r":5,"small":{"1":8,"2":0,"3":19,"5":39,"6":123,"7":71,"8":7,"9":539,"10":267,"11":1019,"12":2315,"13":4587,"14":491,"15":7195,"16":17131,"17":39963,"18":148203},"tail":{"7":71,"8":7,"9":539,"10":267,"11":1019,"12":2315}}];
const late=new Map([[6,{"1":7,"2":0,"5":28,"6":252,"7":60,"8":316,"9":4092,"10":2044,"11":10236}],[7,{"1":28,"2":0,"5":37,"6":549,"7":19,"8":229,"9":1171,"10":4389,"11":7315}],[8,{"1":19,"2":0}]]);
const tile=[0,63,36,45,40,43], origin=64n, full=n=>(n<<1n)^(n|(n>>1n));
const westUpdate=(n,b)=>(n>>1n)^(n|((n<<1n)|BigInt(b)));
const signal=(x,j)=>Number((x>>BigInt(j))&1n);
function eastern(r,D){
  if(r>=6){const e=late.get(r)[D];return e===undefined?null:BigInt(e);}
  const cert=templates[r-1];if(D<=18){const e=cert.small[D];return e===undefined?null:BigInt(e);}
  const q=Math.floor((D-19)/6), cut=12+6*q, block=BigInt(tile[r]);
  const initial=((1n<<BigInt(cut))-1n)/63n*block;
  return initial+(BigInt(cert.tail[7+(D-19)%6])<<BigInt(cut));
}
function ord(n){if(n<0n)n=-n;assert.notEqual(n,0n);let t=0;while(n%2n===0n){n/=2n;t++;}return t;}
let cases=0,spatialBits=0,ticks=0,readoutTicks=0,maxWhite=0,largeWest=0;
const sizes=Array(9).fill(0);
for(let r=1;r<=8;r++){
  const d=r-1,base=BigInt(((d%2===0?5:1)*2**d-2)/3);
  for(const q of [...Array(32).keys(),63,1000,1048575]){
    const n=base+(BigInt(q)<<BigInt(r));let left=0n;
    for(let j=0;j<48;j++)if(signal(n,j))left|=1n<<(origin-1n-BigInt(j));
    for(const D of [...Array(35).keys()].map(x=>x+1).concat([127,511])){
      const e=eastern(r,D);if(e===null)continue;
      let row=left|((1n|(e<<1n))<<origin),west=n;
      for(let t=0;t<r;t++){assert.equal(signal(row,origin),1);row=full(row);west=westUpdate(west,1);ticks++;}
      assert.equal(signal(row,origin),0);
      assert.equal((row>>(origin+1n))% (1n<<BigInt(D)),1n<<BigInt(D-1));spatialBits+=D;
      const expected=1+ord(3n*west-((-2n)**BigInt(D))/2n);
      let len=0;
      while(signal(row,origin)===0){
        const east=Number(len>=D-1);assert.equal(signal(row,origin+1n),east);
        let low=signal(west,0);assert.equal(signal(row,origin-1n),low);
        row=full(row);west=westUpdate(west,0);len++;readoutTicks++;ticks++;
        assert.equal(signal(row,origin),low^east);assert.ok(len<48);
      }
      assert.equal(len,expected);maxWhite=Math.max(len,maxWhite);
      cases++;sizes[r]++;if(q>32)largeWest++;
    }
  }
}
console.log(JSON.stringify({cases,spatialBits,ticks,readoutTicks,maxWhite,largeWest,perRunLength:sizes.slice(1)},null,2));
