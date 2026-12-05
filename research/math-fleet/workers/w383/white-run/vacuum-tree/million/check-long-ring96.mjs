function replay96(w,age){const mask=0xffffffff;let a=(w[0]|(w[1]<<16))>>>0,b=(w[2]|(w[3]<<16))>>>0,c=(w[4]|(w[5]<<16))>>>0;
 function hex(x){return (x>>>0).toString(16).padStart(8,'0');}
 let landmarks=[];for(let t=0;t<=age;t++){if((a|b|c)===0)return {extinction:t,landmarks};if(t%10000000===0||t+2>=age)landmarks.push([t,hex(c)+hex(b)+hex(a)]);
 let A=(((a<<1)|(c>>>31))^(a|((a>>>1)|(b<<31))))>>>0,B=(((b<<1)|(a>>>31))^(b|((b>>>1)|(c<<31))))>>>0,C=(((c<<1)|(b>>>31))^(c|((c>>>1)|(a<<31))))>>>0;a=A;b=B;c=C;}
 return {extinction:null,landmarks};}

const w=[8423,44471,16830,32532,14090,56625],age=92546065;let r=replay96(w,age);if(r.extinction!==age)throw Error('extinction mismatch');console.log(JSON.stringify({word:w,age,...r},null,2));
