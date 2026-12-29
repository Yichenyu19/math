// Run replayPakEqualityStrict(rightSource, monotoneSource), passing file strings of the two
// exact previously frozen certifiers named in the proof companion. No code change except
// replace each specified final non-strict guard by a strict guard, once and only once.
function replayPakEqualityStrict(rightSource, monotoneSource) {
  function replaceUnique(source,oldGuard,newGuard) {
    if (typeof source !== "string" || source.split(oldGuard).length !== 2)
      throw Error("unexpected certificate source, cannot trust strict replacement");
    return source.replace(oldGuard,newGuard);
  }
  const right=replaceUnique(rightSource,
    "if(add(f[i][0],mul(V[i][1],D))[0]<0n)",
    "if(add(f[i][0],mul(V[i][1],D))[0]<=0n)");
  const middle=replaceUnique(monotoneSource,
    "if(mass[0]<amt[1] || (above?mom[0]<want[1]:mom[1]>want[0]))",
    "if(mass[0]<=amt[1] || (above?mom[0]<=want[1]:mom[1]>=want[0]))");
  return {
    right: Function(right+"\nreturn replayPakRight();")(),
    monotone: Function(middle+"\nreturn replayPakMiddle();")(),
  };
}
