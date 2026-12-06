#include <iostream>
#include <string>
#include <algorithm>
int main(){
 std::ios::sync_with_stdio(false);
 std::string w;
 while(std::getline(std::cin,w)){
  if(w.size()!=364 || std::count(w.begin(),w.end(),'1')!=219)return 2;
  for(char &x : w)if(x=='1'){x='0';std::cout<<w<<'\n';x='1';}
 }
 return !std::cout.good();
}
