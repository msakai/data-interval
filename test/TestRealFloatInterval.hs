{-# LANGUAGE TemplateHaskell, RankNTypes, ScopedTypeVariables #-}
module TestRealFloatInterval (realFloatIntervalTestGroup) where

import Test.Tasty.QuickCheck
import Test.Tasty.HUnit
import Test.Tasty.TH

import Data.Interval (Interval, (<=..<))
import qualified Data.RealFloatInterval as Interval

import TestInstances

{--------------------------------------------------------------------
  whole
--------------------------------------------------------------------}

prop_whole_is_top =
  forAll intervals $ \a ->
    Interval.isSubsetOf a Interval.whole

case_nonnull_top =
  Interval.null (Interval.whole :: Interval Double) @?= False

{--------------------------------------------------------------------
  singleton
--------------------------------------------------------------------}

prop_singleton_member =
  forAll arbitrary $ \r ->
    Interval.member (r :: Double) (Interval.singleton r)

{--------------------------------------------------------------------
  fromUnorderedBounds
--------------------------------------------------------------------}

prop_fromUnorderedBounds_consistent_with_interval =
  forAll arbitrary $ \ (a :: Double) bounda b boundb ->
    if a <= b then
      Interval.interval (a, bounda) (b, boundb) ==
      Interval.fromUnorderedBounds (a, bounda) (b, boundb)
    else
      Interval.interval (b, boundb) (a, bounda) ==
      Interval.fromUnorderedBounds (a, bounda) (b, boundb)

{--------------------------------------------------------------------
  member
--------------------------------------------------------------------}

prop_member_isSubsetOf =
  forAll arbitrary $ \(r :: Double) ->
  forAll arbitrary $ \a ->
    Interval.member r a == Interval.isSubsetOf (Interval.singleton r) a

prop_notMember_empty =
  forAll arbitrary $ \(r :: Double) ->
    r `Interval.notMember` Interval.empty

{--------------------------------------------------------------------
  width
--------------------------------------------------------------------}

case_width_null =
  Interval.width Interval.empty @?= (0 :: Double)

case_width_positive =
  Interval.width (0 <=..< 10) @?= (10 :: Double)

prop_width_singleton =
  forAll arbitrary $ \(r :: Double) ->
    Interval.width (Interval.singleton r) == 0

{--------------------------------------------------------------------
  map
--------------------------------------------------------------------}

case_mapMonotonic =
  Interval.mapMonotonic (+1) (0 <=..< 10) @?= ((1 <=..<11) :: Interval Double)

------------------------------------------------------------------------
-- Test harness

realFloatIntervalTestGroup = $(testGroupGenerator)
