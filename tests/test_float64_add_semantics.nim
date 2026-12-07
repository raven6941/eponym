## Narrow experiment for the #674 Nim Float boundary.
##
## The host binding is intentionally simple: Nim's `float64` addition. The
## Eponym wrapper checks only the postulated signature; this file checks that
## generated call path against selected IEEE-754 binary64 vectors. The Python
## harness uses SMT FP theory for a broader differential run.

import std/[math, os, strutils, unittest]
import eponym_mac

proc hostAddFloat(left, right: float64): float64 = left + right
proc deliberatelyWrongAddFloat(left, right: float64): float64 = left - right

eponymBlock:
  import "../lib/float.ep"
  postulate(addFloat, Float -> Float -> Float)
  postulate(wrongAddFloat, Float -> Float -> Float)
  runtimeType(Float, float64)
  bindPostulate(addFloat, hostAddFloat, Float, Float, Float)
  bindPostulate(wrongAddFloat, deliberatelyWrongAddFloat, Float, Float, Float)
  proc checkedAddFloat(left, right: Float): Float = addFloat(left, right)
  proc checkedWrongAddFloat(left, right: Float): Float =
    wrongAddFloat(left, right)
  requireCompiled()

proc fromBits(bits: uint64): float64 {.inline.} = cast[float64](bits)
proc toBits(value: float64): uint64 {.inline.} = cast[uint64](value)

proc parseHexU64(value: string): uint64 =
  for c in value:
    let digit =
      if c in {'0'..'9'}: ord(c) - ord('0')
      elif c in {'a'..'f'}: ord(c) - ord('a') + 10
      elif c in {'A'..'F'}: ord(c) - ord('A') + 10
      else: raise newException(ValueError, "invalid hex digit: " & c)
    result = (result shl 4) or uint64(digit)

proc writeProbe(mode: string) =
  for line in stdin.lines:
    let fields = line.splitWhitespace()
    if fields.len != 2:
      raise newException(ValueError, "probe expects two 16-digit hex operands")
    let left = fromBits(parseHexU64(fields[0]))
    let right = fromBits(parseHexU64(fields[1]))
    let value =
      if mode == "--probe-add": checkedAddFloat(left, right)
      else: checkedWrongAddFloat(left, right)
    echo toHex(toBits(value), 16)

if paramCount() > 0 and paramStr(1).startsWith("--probe-"):
  writeProbe(paramStr(1))
else:
  suite "Nim Float64 addition binding experiment":
    test "ordinary addition and round-to-nearest ties-to-even":
      let one = 0x3ff0000000000000'u64
      let nextAfterOne = 0x3ff0000000000001'u64
      let halfUlpAtOne = 0x3ca0000000000000'u64
      check toBits(checkedAddFloat(fromBits(one), fromBits(0x4000000000000000'u64))) ==
        0x4008000000000000'u64
      check toBits(checkedAddFloat(fromBits(one), fromBits(halfUlpAtOne))) == one
      check toBits(checkedAddFloat(fromBits(nextAfterOne),
        fromBits(halfUlpAtOne))) == 0x3ff0000000000002'u64

    test "subnormal, normal-boundary, and overflow results":
      check toBits(checkedAddFloat(fromBits(1'u64), fromBits(1'u64))) == 2'u64
      check toBits(checkedAddFloat(fromBits(0x000fffffffffffff'u64),
        fromBits(1'u64))) == 0x0010000000000000'u64
      check toBits(checkedAddFloat(fromBits(0x7fefffffffffffff'u64),
        fromBits(0x7fefffffffffffff'u64))) == 0x7ff0000000000000'u64

    test "signed zero, infinities, and NaN classification":
      check toBits(checkedAddFloat(fromBits(0'u64),
        fromBits(0x8000000000000000'u64))) == 0'u64
      check toBits(checkedAddFloat(fromBits(0x8000000000000000'u64),
        fromBits(0x8000000000000000'u64))) == 0x8000000000000000'u64
      check toBits(checkedAddFloat(fromBits(0x7ff0000000000000'u64),
        fromBits(0xbff0000000000000'u64))) == 0x7ff0000000000000'u64
      check classify(checkedAddFloat(fromBits(0x7ff0000000000000'u64),
        fromBits(0xfff0000000000000'u64))) == fcNan
      check classify(checkedAddFloat(fromBits(0x7ff8000000000001'u64),
        fromBits(0x3ff0000000000000'u64))) == fcNan

    test "harness detects the deliberately wrong subtraction adapter":
      let left = fromBits(0x3ff0000000000000'u64)
      let right = fromBits(0x4000000000000000'u64)
      let expected = checkedAddFloat(left, right)
      let wrong = checkedWrongAddFloat(left, right)
      check toBits(expected) == 0x4008000000000000'u64
      check toBits(wrong) == 0xbff0000000000000'u64
      check toBits(wrong) != toBits(expected)
