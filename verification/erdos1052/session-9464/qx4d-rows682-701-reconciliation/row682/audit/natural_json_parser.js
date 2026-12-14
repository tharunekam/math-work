
return function parseNaturalJson(s){
 let i=0; const ws=()=>{while(i<s.length&&/\s/.test(s[i]))i++;};
 function string(){if(s[i]!=='"')throw Error("Expected string");const start=i++;let closed=false;while(i<s.length){const c=s[i++];if(c==="\\"){i++;continue;}if(c==='"'){closed=true;break;}}if(!closed)throw Error("Unclosed string");return JSON.parse(s.slice(start,i));}
 function val(){
  ws();const c=s[i];
  if(c==='"')return string();
  if(c==="{"){i++;const o=Object.create(null);ws();if(s[i]==="}"){i++;return o;}for(;;){ws();const k=string();if(Object.prototype.hasOwnProperty.call(o,k))throw Error("Duplicate key");ws();if(s[i++]!==":")throw Error("Expected colon");o[k]=val();ws();const z=s[i++];if(z==="}")return o;if(z!==",")throw Error("Expected comma");}}
  if(c==="["){i++;const a=[];ws();if(s[i]==="]"){i++;return a;}for(;;){a.push(val());ws();const z=s[i++];if(z==="]")return a;if(z!==",")throw Error("Expected comma");}}
  for(const [word,value] of [["true",true],["false",false],["null",null]])if(s.slice(i,i+word.length)===word){i+=word.length;return value;}
  const m=/^(0|[1-9][0-9]*)/.exec(s.slice(i));if(!m)throw Error("Expected nonnegative integer");i+=m[0].length;return BigInt(m[0]);
 }
 const out=val();ws();if(i!==s.length)throw Error("Trailing JSON data");return out;
};